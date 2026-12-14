// Regolith Docs: the chapter list, the sidebar, the pager, the on-page contents, code
// highlighting and copy buttons, and the search. Every page under /docs/ loads this file.
//
// CHAPTERS is the one list of pages: the sidebar, the pager, the home page's cards and the
// search all read it. A new chapter is one entry here plus its .html file.
(function () {
  "use strict";

  var CHAPTERS = [
    { file: "why.html", title: "Why Regolith", part: "Start", blurb: "The data layer agents need, and why the tools built for people fall short." },
    { file: "setup.html", title: "Setup", part: "Start", blurb: "Add the crate, open a database, write and read your first keys." },
    { file: "how-it-works.html", title: "How it works", part: "Start", blurb: "Memtable, write-ahead log, sorted tables and compaction: the few ideas the rest builds on." },
    { file: "reads-writes.html", title: "Reads and writes", part: "Core", blurb: "Put, get, delete, atomic batches, zero-copy values and range deletes." },
    { file: "snapshots.html", title: "Snapshots", part: "Core", blurb: "Point-in-time reads that never block a writer, through sequence numbers." },
    { file: "iterators.html", title: "Iterators and streams", part: "Core", blurb: "Range scans, prefix scans, tailing iterators and bounded-memory write streams." },
    { file: "transactions.html", title: "Transactions", part: "Core", blurb: "Optimistic and pessimistic transactions, isolation levels, conflicts and retries." },
    { file: "non-blocking.html", title: "Calls that never block", part: "Core", blurb: "Pending instead of waiting: I/O queues, commit tickets and polling." },
    { file: "data-model.html", title: "Shaping data", part: "Data", blurb: "Column families, merge operators, compaction filters, TTL and allocation." },
    { file: "durability.html", title: "Durability and recovery", part: "Safety", blurb: "What a commit promises, when it reaches the disk, and how a crash is replayed." },
    { file: "encryption.html", title: "Encryption at rest", part: "Safety", blurb: "Sealed tables, logs and manifests through a key provider you own." },
    { file: "backups.html", title: "Backups and checkpoints", part: "Safety", blurb: "Backups, restores, hardlinked checkpoints and ingesting tables built elsewhere." },
    { file: "platforms.html", title: "Platforms", part: "Ship it", blurb: "Servers, browsers, WASI and small devices: one engine, the same files." },
    { file: "production.html", title: "Production", part: "Ship it", blurb: "Options that matter, statistics, events, rate limits and health." },
    { file: "errors.html", title: "Errors", part: "Ship it", blurb: "Every error you may meet, what it means and what to do." }
  ];
  var API = "https://docs.rs/regolith/latest/regolith/";

  var page = location.pathname.split("/").pop() || "index.html";
  var current = -1;
  CHAPTERS.forEach(function (c, i) { if (c.file === page) current = i; });

  function el(tag, attrs, html) {
    var n = document.createElement(tag);
    if (attrs) Object.keys(attrs).forEach(function (k) { n.setAttribute(k, attrs[k]); });
    if (html != null) n.innerHTML = html;
    return n;
  }
  function esc(s) {
    return String(s).replace(/[&<>"']/g, function (c) {
      return { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c];
    });
  }
  function num(i) { return (i + 1 < 10 ? "0" : "") + (i + 1); }
  function slug(s) {
    return s.toLowerCase().replace(/<[^>]*>/g, "").replace(/[^a-z0-9]+/g, "-").replace(/^-|-$/g, "");
  }

  var article = document.querySelector(".article");

  // Home page cards.
  var cards = document.querySelector("[data-cards]");
  if (cards) {
    var out = "", part2 = null;
    CHAPTERS.forEach(function (c, i) {
      if (c.part !== part2) {
        if (part2 !== null) out += "</ul>";
        part2 = c.part;
        out += '<h2 id="' + slug(part2) + '">' + esc(part2) + '</h2><ul class="cards">';
      }
      out += '<li><a class="card" href="' + c.file + '"><span class="card__num">' + num(i) +
        '</span><span class="card__title">' + esc(c.title) + '</span><span class="card__blurb">' + esc(c.blurb) + "</span></a></li>";
    });
    cards.innerHTML = out + "</ul>";
  }

  // Headings: every h2 and h3 gets an id and an anchor to it.
  var heads = article ? Array.prototype.slice.call(article.querySelectorAll("h2, h3")) : [];
  heads.forEach(function (h) {
    if (!h.id) h.id = slug(h.textContent);
    var a = el("a", { class: "anchor", href: "#" + h.id, "aria-label": "Link to this section" }, "#");
    h.appendChild(a);
  });
  var h2s = heads.filter(function (h) { return h.tagName === "H2"; });
  function headText(h) { return h.textContent.replace(/#$/, "").trim(); }

  // Sidebar.
  var side = document.getElementById("side");
  if (side) {
    var html = '<a class="side__home" href="./"' + (page === "index.html" ? ' aria-current="page"' : "") + ">Regolith Docs</a>";
    var part = null;
    CHAPTERS.forEach(function (c, i) {
      if (c.part !== part) {
        if (part !== null) html += "</ol>";
        part = c.part;
        html += '<p class="side__part">' + esc(part) + "</p><ol>";
      }
      var here = i === current;
      html += '<li class="side__ch"><a href="' + c.file + '"' + (here ? ' aria-current="page"' : "") +
        '><span class="side__num">' + num(i) + "</span><span>" + esc(c.title) + "</span></a>";
      if (here && h2s.length) {
        html += '<ol class="side__secs">' + h2s.map(function (h) {
          return '<li><a href="#' + h.id + '">' + esc(headText(h)) + "</a></li>";
        }).join("") + "</ol>";
      }
      html += "</li>";
    });
    side.innerHTML = html + "</ol>";

    var scrim = el("div", { class: "scrim" });
    document.body.appendChild(scrim);
    var menu = document.querySelector(".menu-btn");
    function setMenu(open) {
      if (open) { side.setAttribute("data-open", ""); scrim.setAttribute("data-open", ""); }
      else { side.removeAttribute("data-open"); scrim.removeAttribute("data-open"); }
      if (menu) menu.setAttribute("aria-expanded", open ? "true" : "false");
    }
    if (menu) menu.addEventListener("click", function () { setMenu(!side.hasAttribute("data-open")); });
    scrim.addEventListener("click", function () { setMenu(false); });
    side.addEventListener("click", function (e) { if (e.target.closest("a")) setMenu(false); });
    var on = side.querySelector('[aria-current="page"]');
    if (on && on.scrollIntoView && window.innerWidth >= 1024) on.scrollIntoView({ block: "center" });
  }

  // Chapter label, pager and on-page contents.
  if (current >= 0) {
    var c = CHAPTERS[current];
    var eyebrow = document.querySelector(".eyebrow");
    if (eyebrow) eyebrow.textContent = "Chapter " + num(current) + " of " + CHAPTERS.length + " \u00b7 " + c.part;
    var pager = document.querySelector(".pager");
    if (pager) {
      var prev = current > 0 ? CHAPTERS[current - 1] : { file: "./", title: "Regolith Docs" };
      var next = CHAPTERS[current + 1];
      pager.innerHTML =
        '<a href="' + prev.file + '" rel="prev"><span class="pager__dir">Previous</span><span class="pager__title">' + esc(prev.title) + "</span></a>" +
        (next ? '<a href="' + next.file + '" rel="next"><span class="pager__dir">Next</span><span class="pager__title">' + esc(next.title) + "</span></a>" : "");
    }
  }
  var toc = document.querySelector(".toc");
  if (toc && h2s.length) {
    toc.innerHTML = '<p class="toc__title">On this page</p><ol>' + h2s.map(function (h) {
      return '<li><a href="#' + h.id + '">' + esc(headText(h)) + "</a></li>";
    }).join("") + "</ol>";
  }
  if (h2s.length && "IntersectionObserver" in window) {
    var links = Array.prototype.slice.call(document.querySelectorAll('.toc a, .side__secs a'));
    var visible = {};
    var spy = new IntersectionObserver(function (entries) {
      entries.forEach(function (e) { visible[e.target.id] = e.isIntersecting; });
      var active = null;
      for (var i = 0; i < h2s.length; i++) {
        if (visible[h2s[i].id]) { active = h2s[i].id; break; }
      }
      if (!active) {
        // Between headings: the last one above the fold.
        for (var j = h2s.length - 1; j >= 0; j--) {
          if (h2s[j].getBoundingClientRect().top < 120) { active = h2s[j].id; break; }
        }
      }
      links.forEach(function (a) {
        if (a.getAttribute("href") === "#" + active) a.setAttribute("data-active", "");
        else a.removeAttribute("data-active");
      });
    }, { rootMargin: "-70px 0px -65% 0px" });
    h2s.forEach(function (h) { spy.observe(h); });
  }

  // Code: highlighting and a copy button.
  var KW = ("as async await break const continue crate dyn else enum extern false fn for if impl in let loop match mod move mut pub ref return self Self static struct super trait true type unsafe use where while").split(" ");
  var kw = {};
  KW.forEach(function (k) { kw[k] = 1; });
  var RUST = /(\/\/[^\n]*|\/\*[\s\S]*?\*\/)|(b?"(?:\\[\s\S]|[^"\\])*")|(b?'(?:\\.|[^'\\])')|('[A-Za-z_]\w*)|(\b(?:0x[\da-fA-F_]+|\d[\d_]*(?:\.\d[\d_]*)?(?:[eE][+-]?\d+)?)(?:u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize|f32|f64)?\b)|(\b[a-z_]\w*!)|(\b[A-Za-z_]\w*\b)/g;
  var HASH = /(#[^\n]*)|("(?:\\.|[^"\\])*"|'[^'\n]*')/g;
  function wrap(cls, s) { return '<span class="tk-' + cls + '">' + esc(s) + "</span>"; }
  function highlight(src, lang) {
    var re = lang === "rust" ? RUST : HASH, out = "", last = 0, m;
    re.lastIndex = 0;
    while ((m = re.exec(src))) {
      out += esc(src.slice(last, m.index));
      last = re.lastIndex;
      if (lang !== "rust") { out += m[1] ? wrap("cm", m[0]) : wrap("st", m[0]); continue; }
      if (m[1]) out += wrap("cm", m[0]);
      else if (m[2] || m[3]) out += wrap("st", m[0]);
      else if (m[4]) out += wrap("lt", m[0]);
      else if (m[5]) out += wrap("nu", m[0]);
      else if (m[6]) out += wrap("mc", m[0]);
      else if (kw[m[0]]) out += wrap("kw", m[0]);
      else if (/^[A-Z]/.test(m[0])) out += wrap("ty", m[0]);
      else out += esc(m[0]);
    }
    return out + esc(src.slice(last));
  }
  // A Rust line that starts with "# " (or is "#") is hidden, as in rustdoc: it is setup the
  // example needs to run but the reader does not need to see. The page's check compiles and runs
  // the full program; Copy copies it, and "Full program" shows it.
  function unhide(src) {
    var shown = [], full = [], hidden = 0;
    src.split("\n").forEach(function (line) {
      if (line === "#" || line.indexOf("# ") === 0) { full.push(line.slice(2)); hidden++; }
      else { shown.push(line); full.push(line); }
    });
    return { shown: shown.join("\n").replace(/^\n+|\s+$/g, ""), full: full.join("\n"), hidden: hidden };
  }
  Array.prototype.forEach.call(document.querySelectorAll(".code pre code"), function (code) {
    var lang = (code.className.match(/language-(\w+)/) || [])[1];
    var src = code.textContent.replace(/^\n/, "").replace(/\s+$/, "");
    var parts = lang === "rust" ? unhide(src) : { shown: src, full: src, hidden: 0 };
    function show(text) {
      if (lang === "rust" || lang === "toml" || lang === "sh") code.innerHTML = highlight(text, lang);
      else code.textContent = text;
    }
    show(parts.shown);
    var fig = code.closest(".code");
    var tools = el("div", { class: "code__tools" });
    if (parts.hidden) {
      var full = false;
      var toggle = el("button", { type: "button", class: "copy", "aria-pressed": "false",
        title: "Show the setup lines this example runs with" }, "Full program");
      toggle.addEventListener("click", function () {
        full = !full;
        show(full ? parts.full : parts.shown);
        toggle.setAttribute("aria-pressed", full ? "true" : "false");
        toggle.textContent = full ? "Short" : "Full program";
      });
      tools.appendChild(toggle);
    }
    var btn = el("button", { type: "button", class: "copy", "aria-label": "Copy the full program" }, "Copy");
    btn.addEventListener("click", function () {
      function done(ok) {
        btn.textContent = ok ? "Copied" : "Select it";
        btn.setAttribute("data-done", "");
        setTimeout(function () { btn.textContent = "Copy"; btn.removeAttribute("data-done"); }, 1600);
      }
      if (navigator.clipboard) navigator.clipboard.writeText(parts.full + "\n").then(function () { done(true); }, function () { done(false); });
      else done(false);
    });
    tools.appendChild(btn);
    fig.appendChild(tools);
  });

  // ---------- search ----------
  // The index is built in the browser from the pages themselves, the first time the search
  // opens: each chapter is fetched once and cut into one record per section. Nothing is
  // generated ahead of time, so the search can never disagree with the pages it finds.
  var dialog = el("div", { class: "search", role: "dialog", "aria-modal": "true", "aria-label": "Search the docs" },
    '<div class="search__box">' +
    '<label class="search__field"><svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" aria-hidden="true"><circle cx="11" cy="11" r="7"/><path d="m20 20-3.5-3.5"/></svg>' +
    '<span class="visually-hidden">Search</span><input class="search__input" type="search" placeholder="Search the docs" autocomplete="off" spellcheck="false" role="combobox" aria-expanded="true" aria-controls="search-results" aria-autocomplete="list"></label>' +
    '<ul class="search__results" id="search-results" role="listbox"></ul>' +
    '<div class="search__foot"><span><kbd>\u2191</kbd><kbd>\u2193</kbd> move</span><span><kbd>Enter</kbd> open</span><span><kbd>Esc</kbd> close</span></div>' +
    "</div>");
  document.body.appendChild(dialog);
  var input = dialog.querySelector(".search__input");
  var list = dialog.querySelector(".search__results");
  var records = null, loading = null, selected = 0, opener = null;

  function pageRecords(file, chapter, doc) {
    var art = doc.querySelector(".article");
    if (!art) return [];
    var recs = [], cur = { file: file, chapter: chapter, title: chapter, id: "", text: [] };
    Array.prototype.forEach.call(art.children, function (n) {
      if (n.tagName === "H2" || n.tagName === "H3") {
        recs.push(cur);
        var t = n.textContent.replace(/#$/, "").trim();
        cur = { file: file, chapter: chapter, title: t, id: n.id || slug(t), text: [] };
      } else if (n.tagName !== "H1" && !n.classList.contains("eyebrow")) {
        cur.text.push(n.textContent);
      }
    });
    recs.push(cur);
    return recs.map(function (r) {
      var text = r.text.join(" ").replace(/\s+/g, " ").trim();
      return { file: r.file, chapter: r.chapter, title: r.title, id: r.id, text: text, lt: r.title.toLowerCase(), lx: text.toLowerCase() };
    });
  }
  function load() {
    if (records) return Promise.resolve(records);
    if (loading) return loading;
    var pages = [{ file: "index.html", title: "Regolith Docs" }].concat(CHAPTERS);
    loading = Promise.all(pages.map(function (p) {
      return fetch(p.file).then(function (r) {
        if (!r.ok) throw new Error(p.file + ": " + r.status);
        return r.text();
      }).then(function (t) {
        return pageRecords(p.file, p.title, new DOMParser().parseFromString(t, "text/html"));
      }, function () { return null; });
    })).then(function (all) {
      var missing = all.filter(function (a) { return a === null; }).length;
      records = [].concat.apply([], all.filter(Boolean));
      records.missing = missing;
      return records;
    });
    return loading;
  }
  function tokens(q) {
    return q.toLowerCase().split(/[^\p{L}\p{N}_]+/u).filter(Boolean);
  }
  function score(r, toks, phrase) {
    var s = 0;
    for (var i = 0; i < toks.length; i++) {
      var t = toks[i], inTitle = r.lt.indexOf(t) >= 0, inText = r.lx.indexOf(t) >= 0;
      if (!inTitle && !inText && r.chapter.toLowerCase().indexOf(t) < 0) return 0;
      if (inTitle) s += new RegExp("(^|[^a-z0-9_])" + t.replace(/[.*+?^${}()|[\]\\]/g, "\\$&") + "([^a-z0-9_]|$)").test(r.lt) ? 14 : 9;
      if (inText) {
        var n = 0, k = -1;
        while ((k = r.lx.indexOf(t, k + 1)) >= 0 && n < 6) n++;
        s += n;
      }
    }
    if (phrase && toks.length > 1) {
      if (r.lt.indexOf(phrase) >= 0) s += 20;
      else if (r.lx.indexOf(phrase) >= 0) s += 8;
    }
    if (!r.id) s += 1;
    return s;
  }
  function mark(text, toks) {
    var re = new RegExp("(" + toks.map(function (t) { return t.replace(/[.*+?^${}()|[\]\\]/g, "\\$&"); }).join("|") + ")", "gi");
    return esc(text).replace(re, "<mark>$1</mark>");
  }
  function snippet(r, toks) {
    var at = -1;
    for (var i = 0; i < toks.length && at < 0; i++) at = r.lx.indexOf(toks[i]);
    if (at < 0) return r.text.slice(0, 160);
    var start = Math.max(0, at - 60);
    var s = r.text.slice(start, start + 180);
    return (start > 0 ? "\u2026" : "") + s + (start + 180 < r.text.length ? "\u2026" : "");
  }
  function render() {
    var q = input.value.trim();
    var toks = tokens(q);
    if (!toks.length) {
      list.innerHTML = CHAPTERS.map(function (c, i) {
        return '<li role="option"><a href="' + c.file + '" aria-selected="' + (i === 0) + '"><span class="search__where">' + num(i) + " \u00b7 " + esc(c.part) +
          '</span><span class="search__title">' + esc(c.title) + '</span><span class="search__snip">' + esc(c.blurb) + "</span></a></li>";
      }).join("");
      selected = 0;
      return;
    }
    if (!records) {
      list.innerHTML = '<li class="search__empty">Loading the index\u2026</li>';
      load().then(render);
      return;
    }
    var phrase = toks.join(" ");
    var hits = records.map(function (r) { return { r: r, s: score(r, toks, phrase) }; })
      .filter(function (h) { return h.s > 0; })
      .sort(function (a, b) { return b.s - a.s; })
      .slice(0, 40);
    var apiHref = API + "?search=" + encodeURIComponent(q);
    var api = '<li role="option"><a href="' + apiHref + '" aria-selected="false"><span class="search__where">API reference \u00b7 docs.rs</span>' +
      '<span class="search__title">Search the API for \u201c' + esc(q) + '\u201d</span></a></li>';
    var warn = records.missing ? '<li class="search__empty">' + records.missing + " page(s) could not be loaded, so some results may be missing. Reload to try again.</li>" : "";
    list.innerHTML = warn + (hits.length ? hits.map(function (h) {
      var r = h.r, href = r.file + (r.id ? "#" + r.id : "");
      var where = r.id ? r.chapter : (r.file === "index.html" ? "Docs" : "Chapter");
      return '<li role="option"><a href="' + href + '" aria-selected="false"><span class="search__where">' + esc(where) +
        '</span><span class="search__title">' + mark(r.title, toks) + '</span><span class="search__snip">' + mark(snippet(r, toks), toks) + "</span></a></li>";
    }).join("") : '<li class="search__empty">No page mentions \u201c' + esc(q) + "\u201d.</li>") + api;
    selected = 0;
    select(0);
  }
  function options() { return Array.prototype.slice.call(list.querySelectorAll("a")); }
  function select(i) {
    var opts = options();
    if (!opts.length) return;
    selected = (i + opts.length) % opts.length;
    opts.forEach(function (a, j) { a.setAttribute("aria-selected", j === selected ? "true" : "false"); });
    opts[selected].scrollIntoView({ block: "nearest" });
  }
  function open(q) {
    opener = document.activeElement;
    dialog.setAttribute("data-open", "");
    document.documentElement.style.overflow = "hidden";
    if (typeof q === "string") input.value = q;
    render();
    input.focus();
    input.select();
    load();
  }
  function close() {
    dialog.removeAttribute("data-open");
    document.documentElement.style.overflow = "";
    if (opener && opener.focus) opener.focus();
  }
  input.addEventListener("input", render);
  input.addEventListener("keydown", function (e) {
    if (e.key === "ArrowDown") { e.preventDefault(); select(selected + 1); }
    else if (e.key === "ArrowUp") { e.preventDefault(); select(selected - 1); }
    else if (e.key === "Enter") {
      var a = options()[selected];
      if (a) { e.preventDefault(); close(); location.href = a.href; }
    }
  });
  dialog.addEventListener("click", function (e) {
    if (e.target === dialog) close();
    else if (e.target.closest("a")) close();
  });
  document.addEventListener("keydown", function (e) {
    var typing = /^(INPUT|TEXTAREA|SELECT)$/.test(document.activeElement.tagName) || document.activeElement.isContentEditable;
    if ((e.key === "k" || e.key === "K") && (e.metaKey || e.ctrlKey)) {
      e.preventDefault();
      if (dialog.hasAttribute("data-open")) close(); else open();
    } else if (e.key === "/" && !typing && !dialog.hasAttribute("data-open")) {
      e.preventDefault();
      open();
    } else if (e.key === "Escape" && dialog.hasAttribute("data-open")) {
      close();
    }
  });
  Array.prototype.forEach.call(document.querySelectorAll("[data-search]"), function (b) {
    b.addEventListener("click", function () { open(); });
  });
  var mac = /Mac|iPhone|iPad/.test(navigator.platform || navigator.userAgent);
  Array.prototype.forEach.call(document.querySelectorAll("[data-mod]"), function (k) { k.textContent = mac ? "\u2318" : "Ctrl"; });
  var q0 = new URLSearchParams(location.search).get("q");
  if (q0) open(q0);
})();
