#!/usr/bin/env python3
"""Add the public overview to a successful everything.tex HTML export."""

from dataclasses import dataclass, field
from datetime import datetime, timezone
from html import escape
from pathlib import Path
import shutil
import subprocess
from string import Template
from urllib.parse import quote


REPOSITORY = Path(__file__).resolve().parent.parent
SUBJECTS = {
    "cardinal": "Cardinals",
    "function": "Functions",
    "logic": "Logic",
    "nat": "Natural numbers",
    "order": "Orders",
    "ordinal": "Ordinals",
    "reduction": "Reduction systems",
    "relation": "Relations",
    "set": "Sets",
    "silver": "Silver's theorem",
    "stationary": "Stationary sets",
    "structure": "Structures",
    "surreal": "Surreal numbers",
    "everything": "Complete theory index",
}


@dataclass
class Theory:
    page: Path | None = None
    children: dict = field(default_factory=dict)


def label(name):
    return SUBJECTS.get(name, name.replace("-", " ").replace("_", " ").capitalize())


def link(page, title):
    href = quote(page.with_suffix("").as_posix(), safe="/")
    return f'<a href="{escape(href, quote=True)}">{escape(title)}</a>'


def theory_list(children):
    items = []
    for name, theory in sorted(children.items()):
        title = label(name)
        entry = link(theory.page, title) if theory.page else escape(title)
        if theory.children:
            entry += "\n" + theory_list(theory.children)
        items.append(f"<li>{entry}</li>")
    return "<ul>\n" + "\n".join(items) + "\n</ul>"


def overview(output):
    declarations = Path("library/everything/declarations.html")
    required = [Path("library/everything.html"), declarations,
                Path("_static/naproche-html.css"), Path("_static/naproche-html.js")]
    for path in required:
        if not (output / path).is_file():
            raise ValueError(f"Missing {path}; first export library/everything.tex with --html")

    root = Theory()
    pages = sorted(path.relative_to(output) for path in (output / "library").rglob("*.html"))
    pages.remove(declarations)
    for page in pages:
        node = root
        for part in page.relative_to("library").with_suffix("").parts:
            node = node.children.setdefault(part, Theory())
        node.page = page

    general = {name: node for name, node in root.children.items() if not node.children}
    sections = [('general', 'General', theory_list(general))] if general else []
    for name, node in sorted(root.children.items()):
        if not node.children:
            continue
        contents = ""
        if node.page:
            contents = f'<p>{link(node.page, label(name) + " — basic theory")}</p>\n'
        contents += theory_list(node.children)
        sections.append((name, label(name), contents))

    navigation = "\n".join(
        f'<li><a href="#{escape(name)}">{escape(title)}</a></li>'
        for name, title, _ in sections)
    hierarchy = "\n".join(
        f'<section aria-labelledby="{escape(name)}">\n'
        f'<h2 id="{escape(name)}">{escape(title)}</h2>\n{contents}\n</section>'
        for name, title, contents in sections)
    return navigation, hierarchy, len(pages)


def main():
    output = REPOSITORY / "html"
    navigation, hierarchy, count = overview(output)
    revision = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=REPOSITORY, text=True).strip()
    dirty = subprocess.check_output(
        ["git", "status", "--porcelain"], cwd=REPOSITORY, text=True).strip()
    built = datetime.now(timezone.utc)
    template = Template((REPOSITORY / "site/index.html").read_text(encoding="utf-8"))
    page = template.substitute(
        navigation=navigation, hierarchy=hierarchy, count=count,
        revision=revision, short_revision=revision[:12],
        local_changes=" (with local changes)" if dirty else "",
        built=built.isoformat(timespec="seconds"), date=built.strftime("%d %B %Y"))
    shutil.copyfile(REPOSITORY / "site/library.css", output / "_static/library.css")
    (output / "index.html").write_text(page, encoding="utf-8")
    print(f"Built library overview: {count} theories in {output / 'index.html'}")


if __name__ == "__main__":
    main()
