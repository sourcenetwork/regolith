#!/usr/bin/env python3
"""Writes the Docs for language models: llms.txt, llms-full.txt and docs/<page>.md.

    python3 .github/docs/build_llms.py [--check]

llms.txt     what Regolith is and where each page is as Markdown, in reading order
llms-full.txt every page as Markdown in one file
docs/*.md    each page as Markdown, next to its .html

The chapter order and blurbs come from CHAPTERS in docs/docs.js, the list the sidebar reads, and the
text from each page's <article>. Code blocks are written as the full program the example check
compiles and runs (hidden setup lines included). The Docs workflow runs this on every push to
gh-pages and commits what changed; --check exits 1 when a written file is out of date.
"""

import argparse
import html
import re
import sys
from html.parser import HTMLParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DOCS = ROOT / "docs"
SITE = "https://sourcenetwork.github.io/regolith/"
API = "https://docs.rs/regolith"
VOID = {"br", "hr", "img", "meta", "link", "input", "wbr"}


class Node:
    def __init__(self, tag, attrs, parent=None):
        self.tag, self.attrs, self.parent, self.kids = tag, dict(attrs), parent, []

    def cls(self):
        return self.attrs.get("class") or ""

    def text(self):
        return "".join(k if isinstance(k, str) else k.text() for k in self.kids)


class Tree(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.root = self.at = Node("#root", [])

    def handle_starttag(self, tag, attrs):
        node = Node(tag, attrs, self.at)
        self.at.kids.append(node)
        if tag not in VOID:
            self.at = node

    def handle_endtag(self, tag):
        node = self.at
        while node is not self.root and node.tag != tag:
            node = node.parent
        if node is not self.root:
            self.at = node.parent

    def handle_data(self, data):
        self.at.kids.append(data)


def find(node, test):
    if isinstance(node, str):
        return None
    if test(node):
        return node
    for k in node.kids:
        hit = find(k, test)
        if hit:
            return hit
    return None


def link(href, page):
    if href.startswith(("http://", "https://", "mailto:")):
        return href
    if href.startswith("#"):
        return f"{SITE}docs/{page}{href}"
    if href.startswith("../"):
        return SITE + href[3:]
    target = href if href != "./" else ""
    return f"{SITE}docs/{target}"


def inline(node, page):
    out = []
    for k in node.kids:
        if isinstance(k, str):
            out.append(re.sub(r"\s+", " ", k))
        elif k.tag == "code":
            out.append("`" + k.text() + "`")
        elif k.tag in ("strong", "b"):
            out.append("**" + inline(k, page).strip() + "**")
        elif k.tag in ("em", "i"):
            out.append("*" + inline(k, page).strip() + "*")
        elif k.tag == "a":
            if "anchor" in k.cls():
                continue
            out.append(f"[{inline(k, page).strip()}]({link(k.attrs.get('href', ''), page)})")
        elif k.tag == "kbd":
            out.append("`" + k.text() + "`")
        elif k.tag == "br":
            out.append("\n")
        else:
            out.append(inline(k, page))
    return "".join(out)


def program(text):
    lines = []
    for line in text.strip("\n").split("\n"):
        lines.append("" if line == "#" else line[2:] if line.startswith("# ") else line)
    return "\n".join(lines).strip("\n")


def blocks(node, page, out):
    for k in node.kids:
        if isinstance(k, str):
            if k.strip():
                out.append(re.sub(r"\s+", " ", k).strip())
            continue
        c = k.cls()
        if k.tag in ("h1", "h2", "h3", "h4"):
            out.append("#" * int(k.tag[1]) + " " + inline(k, page).strip())
        elif k.tag == "p" and "eyebrow" in c:
            continue
        elif k.tag == "p":
            out.append(inline(k, page).strip())
        elif k.tag in ("ul", "ol"):
            items = [kid for kid in k.kids if not isinstance(kid, str) and kid.tag == "li"]
            out.append("\n".join(
                (f"{i + 1}. " if k.tag == "ol" else "- ") + inline(li, page).strip() for i, li in enumerate(items)))
        elif k.tag == "figure" and "code" in c:
            cap = find(k, lambda n: n.tag == "figcaption")
            code = find(k, lambda n: n.tag == "code")
            lang = (re.search(r"language-(\w+)", code.cls() if code else "") or [None, ""])[1]
            body = code.text() if code else ""
            body = program(body) if lang == "rust" else body.strip("\n")
            if cap:
                out.append(f"`{cap.text().strip()}`:")
            out.append(f"```{lang}\n{body}\n```")
        elif k.tag == "pre":
            out.append("```\n" + k.text().strip("\n") + "\n```")
        elif k.tag == "aside" and "why" in c or k.tag == "div" and "note" in c:
            inner = []
            blocks(k, page, inner)
            if inner and "__title" not in inner[0] and find(k, lambda n: "__title" in n.cls()):
                inner[0] = "**" + inner[0] + "**"
            out.append("\n".join("> " + line if line else ">" for line in "\n\n".join(inner).split("\n")))
        elif k.tag == "div" and "table" in c:
            rows = []
            for tr in iter_tags(k, "tr"):
                cells = [inline(td, page).strip().replace("|", "\\|") for td in tr.kids
                         if not isinstance(td, str) and td.tag in ("th", "td")]
                rows.append("| " + " | ".join(cells) + " |")
                if len(rows) == 1:
                    rows.append("|" + "---|" * len(cells))
            out.append("\n".join(rows))
        elif k.tag == "div" and "contrast" in c:
            for col in [kid for kid in k.kids if not isinstance(kid, str)]:
                blocks(col, page, out)
        elif "data-cards" in k.attrs:
            continue
        else:
            blocks(k, page, out)


def iter_tags(node, tag):
    for k in node.kids:
        if isinstance(k, str):
            continue
        if k.tag == tag:
            yield k
        else:
            yield from iter_tags(k, tag)


def chapters():
    js = (DOCS / "docs.js").read_text()
    entries = re.findall(r'\{ file: "([^"]+)", title: "([^"]+)", part: "([^"]+)", blurb: "([^"]+)" \}', js)
    if not entries:
        sys.exit("build_llms: found no CHAPTERS entries in docs/docs.js")
    return entries


def page_markdown(file):
    tree = Tree()
    tree.feed((DOCS / file).read_text())
    article = find(tree.root, lambda n: n.tag == "article")
    if article is None:
        sys.exit(f"build_llms: docs/{file} has no <article>")
    out = []
    blocks(article, file, out)
    text = "\n\n".join(b for b in out if b)
    return html.unescape(text).strip() + "\n"


def build():
    files = {}
    entries = chapters()
    pages = [("index.html", "Regolith Docs", "", "")] + entries
    md = {}
    for file, title, _part, _blurb in pages:
        md[file] = page_markdown(file)
        url = SITE + "docs/" + (file if file != "index.html" else "")
        files[DOCS / (Path(file).stem + ".md")] = f"{md[file].rstrip()}\n\nThe page: {url}\n"
    home = md["index.html"].split("\n\n")
    lede = next((p for p in home[1:] if p and not p.startswith(("#", ">", "-", "|"))), "")
    lines = ["# Regolith", "", f"> {lede}", "",
             "Regolith is an embedded, transactional key-value storage engine written in pure Rust. "
             "These are its Docs as Markdown, in reading order. Every Rust example is a full program "
             "the site's check compiles, lints and runs before it is published. The API reference "
             f"is at {API}.", ""]
    part = None
    for file, title, p, blurb in entries:
        if p != part:
            part = p
            lines += [f"## {part}", ""] if len(lines) and lines[-1] == "" else ["", f"## {part}", ""]
        lines.append(f"- [{title}]({SITE}docs/{Path(file).stem}.md): {blurb}")
    lines += ["", "## Optional", "",
              f"- [All pages in one file]({SITE}llms-full.txt): every page above, in order",
              f"- [API reference]({API}): every public item", ""]
    files[ROOT / "llms.txt"] = "\n".join(lines)
    full = ["# Regolith Docs", "", f"Every page of {SITE}docs/ as Markdown, in reading order.", ""]
    for file, *_ in pages:
        full += ["---", "", files[DOCS / (Path(file).stem + ".md")]]
    files[ROOT / "llms-full.txt"] = "\n".join(full)
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--check", action="store_true", help="exit 1 if a written file is out of date")
    args = parser.parse_args()
    stale = []
    for path, text in build().items():
        if path.exists() and path.read_text() == text:
            continue
        stale.append(path.relative_to(ROOT))
        if not args.check:
            path.write_text(text)
    if args.check and stale:
        sys.exit("build_llms: out of date: " + ", ".join(map(str, stale)))
    print(f"build_llms: {len(stale)} file(s) {'stale' if args.check else 'written'}")


if __name__ == "__main__":
    main()
