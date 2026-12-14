#!/usr/bin/env python3
"""Compiles, lints and runs every Rust example on the Docs pages (docs/*.html).

    python3 .github/docs/check_examples.py [--work DIR] [--no-run]

Every `<code class="language-rust">` block on a page is one program. Lines that start with `# `
(or are exactly `#`) are hidden on the page and part of the program, as in rustdoc: they carry the
setup a short example leaves out. After unhiding, every block must have a `fn main`, or be a test
file (it holds `#[test]` functions): those are built as integration tests and run with `cargo test`.

Attributes on the block's `<figure class="code">`:

    data-target="wasm32-unknown-unknown"   built for that target only (cargo check), never run
    data-run="no"                          built and linted, not run (a server, an endless loop)

Each host program is built, linted with clippy at -D warnings, and run to exit status 0 in an empty
directory of its own, within RUN_LIMIT seconds. The crate is built against REGOLITH below: change
that line when the pages move to another release.
"""

import argparse
import html
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REGOLITH = 'regolith = { git = "https://github.com/sourcenetwork/regolith", tag = "v0.2.6" }'
RUN_LIMIT = 60
ROOT = Path(__file__).resolve().parents[2]
DOCS = ROOT / "docs"
FIGURE = re.compile(r'<figure class="code"([^>]*)>(.*?)</figure>', re.S)
RUST = re.compile(r'<code class="language-rust">(.*?)</code>', re.S)


def fail(message):
    sys.exit(f"check_examples: {message}")


def program(block):
    """The full program of a block: tags removed, entities decoded, hidden lines shown."""
    text = html.unescape(re.sub(r"<[^>]+>", "", block))
    lines = []
    for line in text.strip("\n").split("\n"):
        if line == "#":
            lines.append("")
        elif line.startswith("# "):
            lines.append(line[2:])
        else:
            lines.append(line)
    return "\n".join(lines).rstrip() + "\n"


def examples():
    """(name, page, target, run, source) for every Rust block, in page order."""
    found = []
    for page in sorted(DOCS.glob("*.html")):
        n = 0
        for attrs, body in FIGURE.findall(page.read_text()):
            code = RUST.search(body)
            if not code:
                continue
            n += 1
            name = f"{page.stem}-{n:02}"
            target = (re.search(r'data-target="([^"]+)"', attrs) or [None, None])[1]
            run = 'data-run="no"' not in attrs and target is None
            source = program(code.group(1))
            test = "#[test]" in source
            if not test and not re.search(r"\bfn main\s*\(", source):
                fail(f"{page.name} example {n} has no fn main: give it hidden setup lines (`# `)")
            found.append((name, page.name, target, "test" if test else run, source))
    return found


def write_crate(dir, name, bins):
    (dir / "src" / "bin").mkdir(parents=True, exist_ok=True)
    (dir / "tests").mkdir(exist_ok=True)
    (dir / "Cargo.toml").write_text(
        f'[package]\nname = "{name}"\nversion = "0.0.0"\nedition = "2024"\npublish = false\n\n'
        f"[dependencies]\n{REGOLITH}\n\n[workspace]\n")
    for bin_name, _page, _target, run, source in bins:
        (dir / ("tests" if run == "test" else "src/bin") / f"{bin_name}.rs").write_text(source)


def cargo(dir, *args):
    command = ["cargo", *args]
    print("check_examples: " + " ".join(command), file=sys.stderr, flush=True)
    if subprocess.run(command, cwd=dir).returncode != 0:
        fail(f"cargo {args[0]} failed in {dir}")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--work", default=os.path.join(tempfile.gettempdir(), "regolith-docs-check"))
    parser.add_argument("--no-run", action="store_true", help="build and lint only")
    args = parser.parse_args()
    work = Path(args.work).resolve()
    found = examples()
    targets = {}
    for ex in found:
        targets.setdefault(ex[2], []).append(ex)
    for target, bins in targets.items():
        dir = work / (target or "host")
        for old in ("src", "tests"):
            if (dir / old).exists():
                shutil.rmtree(dir / old)
        write_crate(dir, "docs-examples", bins)
        flags = ["--target", target] if target else []
        cargo(dir, "clippy", "--bins", "--tests", *flags, "--", "-D", "warnings")
        if target is None:
            cargo(dir, "build", "--bins")
    ran = 0
    if not args.no_run:
        bin_dir = work / "host" / "target" / "debug"
        for name, page, _target, run, _source in targets.get(None, []):
            if run is not True:
                continue
            with tempfile.TemporaryDirectory(prefix=f"docs-{name}-") as cwd:
                try:
                    done = subprocess.run([str(bin_dir / name)], cwd=cwd, capture_output=True, text=True,
                                          timeout=RUN_LIMIT)
                except subprocess.TimeoutExpired:
                    fail(f"{name} ({page}) did not end within {RUN_LIMIT} seconds")
            if done.returncode != 0:
                fail(f"{name} ({page}) exited with {done.returncode}:\n{done.stdout}{done.stderr}")
            ran += 1
        tests = [ex[0] for ex in targets.get(None, []) if ex[3] == "test"]
        if tests:
            cargo(work / "host", "test", *[arg for name in tests for arg in ("--test", name)])
            ran += len(tests)
    built = len(found)
    print(f"check_examples: {built} examples built and linted, {ran} ran and passed "
          f"({built - ran} build-only)")


if __name__ == "__main__":
    main()
