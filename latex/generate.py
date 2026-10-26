#!/usr/bin/env python3
"""Refresh the LaTeX import list and notation from the maintained library."""

import argparse
from pathlib import Path
import re
import xml.etree.ElementTree as ET

HERE = Path(__file__).resolve().parent
LIBRARY = HERE.parent / "library"

# Source spellings that differ from their lexicon declaration markers.
ALIASES = {
    "CoordExpr": "coordinate_expression",
    "converse": "converse_relation", "downward": "downward_closure",
    "upward": "upward_closure", "equivalenceClass": "equiv_class",
    "equivfrompartition": "equivalence_from_partition", "identity": "id",
    "bipartitions": "bipartitions_of_a_set",
    "surrealNeg": "surreal_negation", "surrealNegSet": "surreal_negation_set",
    "birthday": "surreal_birthday", "surrealEq": "surreal_eq_initial",
    "surrealAddLeft": "surreal_add_left_options",
    "surrealAddRight": "surreal_add_right_options",
    "surrealCutBirthdays": "surreal_cut_intervener_birthdays",
    "surrealStageRec": "surreal_stage_recursion",
    "uniformMapConverges": "uniform_map_convergence",
    "tietzeStageInvariant": "tietze_stage_invariant_def",
    "directLimitMediator": "group_direct_limit_mediator",
    "atBottom": "at_bottom_filter", "atTop": "at_top_filter",
    "cardLe": "cardinal_le", "cardLt": "cardinal_lt",
    "cardOne": "cardinal_one", "cardTwo": "cardinal_two",
    "cardZero": "cardinal_zero", "cardPower": "cardinal_power",
    "cardProduct": "cardinal_product", "cardSum": "cardinal_sum",
    "cardSucc": "cardinal_successor",
    "directLimitCocone": "group_direct_limit_cocone",
    "directLimitInverse": "group_direct_limit_inverse",
    "directLimitMultiplication": "group_direct_limit_multiplication",
    "fibre": "function_fibre", "fibres": "function_fibres",
    "filterClusters": "filter_cluster_point",
    "metricCauchy": "metric_cauchy_sequence",
    "metricConverges": "metric_convergence",
    "naturalMul": "natural_multiplication",
    "orderStrictRelation": "ordered_set_strict_relation",
    "relativeComplements": "relative_complement_family",
    "ringStrictOrder": "ordered_algebra_strict_relation",
    "surrealAbs": "surreal_absolute_value", "surrealDiv": "surreal_division",
    "topologicalSequenceConverges": "topological_sequence_convergence",
    "uniformFilterConverges": "uniform_filter_convergence",
    "uniformSequenceConverges": "uniform_sequence_convergence",
}
for suffix in ("Lower", "Upper", "AddLower", "AddUpper", "MulLower", "MulUpper",
               "PositiveLower", "ReciprocalLower", "ReciprocalUpper",
               "SqrtLower", "SqrtUpper", "SupLower", "SupUpper"):
    ALIASES["real" + suffix] = "surreal_real_" + re.sub(r"(?<!^)([A-Z])", r"_\1", suffix).lower()

SYMBOLS = dict(zip(
    "¬¯·×ΦΨειπτφωℕℚℝℤℬ←↑→↓↾∅∈∉∋∏∑−∖∘∞∧∨∩∪∼≈≠≤≥≺≼⊂⊆⊇⊔⊕⊤⊥⋀⋁⋈⌢△⟨⟩",
    [r"\neg", r"\bar{}", r"\cdot", r"\times", r"\Phi", r"\Psi",
     r"\varepsilon", r"\iota", r"\pi", r"\tau", r"\varphi", r"\omega",
     r"\mathbb{N}", r"\mathbb{Q}", r"\mathbb{R}", r"\mathbb{Z}", r"\mathcal{B}",
     r"\leftarrow", r"\uparrow", r"\rightarrow", r"\downarrow", r"\upharpoonright",
     r"\emptyset", r"\in", r"\notin", r"\ni", r"\prod", r"\sum", "-",
     r"\setminus", r"\circ", r"\infty", r"\wedge", r"\vee", r"\cap", r"\cup",
     r"\sim", r"\approx", r"\neq", r"\leq", r"\geq", r"\prec", r"\preccurlyeq",
     r"\subset", r"\subseteq", r"\supseteq", r"\sqcup", r"\oplus", r"\top",
     r"\bot", r"\bigwedge", r"\bigvee", r"\bowtie", r"\frown", r"\triangle",
     r"\langle", r"\rangle"], strict=True))
SYMBOLS.update({"∐": r"\coprod", "∗": r"\ast", "⊴": r"\unlhd",
                "⊣": r"\dashv", "α": r"\alpha", "σ": r"\sigma", "η": r"\eta"})
SYMBOLS.update({"≡": r"\equiv", "⋊": r"\rtimes", "{": r"\{", "}": r"\}", "_": r"\_", "&": r"\&", "#": r"\#", "%": r"\%"})


def tex_text(value):
    if value == "⋈̸":
        return r"\not\bowtie"
    pieces = []
    for char in value:
        if ord(char) > 127 and char not in SYMBOLS:
            raise ValueError(f"Unsupported notation character: {char!r}")
        replacement = SYMBOLS.get(char, char)
        pieces.append(replacement + (" " if replacement.startswith("\\") else ""))
    return "".join(pieces).rstrip()


def mathml(node):
    tag = node.tag
    if re.fullmatch(r"x[1-9]", tag):
        return "#" + tag[1:]
    children = [mathml(child) for child in node]
    if tag in {"math", "mrow"}:
        # MathML stretches the surrounding parentheses to the stacked entries.
        # Let TeX choose matching delimiters too, including inside subscripts.
        if (len(node) == 3 and node[0].tag == node[2].tag == "mo"
                and node[0].text == "(" and node[2].text == ")"
                and node[1].tag == "mfrac" and node[1].get("linethickness") == "0"):
            return r"\binom{" + mathml(node[1][0]) + "}{" + mathml(node[1][1]) + "}"
        return "".join(children)
    if tag in {"mi", "mo", "mn", "mtext"}:
        value = node.text or ""
        if tag == "mo" and value in {",", ";"}:
            return value + r"\allowbreak "
        text = tex_text(value)
        variant = node.get("mathvariant")
        if variant:
            font = {"normal": "mathrm", "script": "mathcal",
                    "double-struck": "mathbb", "sans-serif": "mathsf"}[variant]
            return "\\" + font + "{" + text + "}"
        if tag == "mtext":
            return r"\text{" + text + "}"
        if tag == "mi" and len(value) > 1:
            return r"\operatorname{" + text + "}"
        return "{" + text + "}" if tag == "mi" else text + " "
    if tag == "msub":
        return "{" + children[0] + "}_{" + children[1] + "}"
    if tag == "msup":
        return "{" + children[0] + "}^{" + children[1] + "}"
    if tag == "msubsup":
        return "{" + children[0] + "}_{" + children[1] + "}^{" + children[2] + "}"
    if tag == "mfrac" and node.get("linethickness") == "0":
        return r"\genfrac{}{}{0pt}{}{" + children[0] + "}{" + children[1] + "}"
    if tag == "mfrac":
        return r"\frac{" + children[0] + "}{" + children[1] + "}"
    if tag == "msqrt":
        return r"\sqrt{" + "".join(children) + "}"
    if tag == "mover" and node[1].text == "¯":
        return r"\overline{" + children[0] + "}"
    if tag == "mover" and node[1].text == "^":
        return r"\widehat{" + children[0] + "}"
    if tag == "mspace":
        return r"\;"
    raise ValueError(f"Unsupported MathML: {ET.tostring(node, encoding='unicode')}")


def source_closure():
    """Dependency order, with the implicit prelude first and each file once."""
    sources = {}
    active = set()

    def visit(name):
        if name in active:
            raise ValueError(f"Import cycle at {name}")
        if name in sources:
            return
        path = (LIBRARY / name).resolve()
        if not path.is_relative_to(LIBRARY.resolve()):
            raise ValueError(f"Import outside library: {name}")
        active.add(name)
        source = re.sub(r"(?<!\\)%[^\n]*", "", path.read_text())
        for dependency in re.findall(r"\\import\{([^}]+)\}", source):
            visit(dependency)
        active.remove(name)
        sources[name] = source

    visit("prelude.tex")
    visit("everything.tex")
    return sources


def notation(sources):
    rows = {}
    normalize = lambda value: value.replace("_", "").lower()
    for line in (LIBRARY / "lexicon.tsv").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        category, marker, arity, template = line.split("\t")
        rows.setdefault(marker, []).append((category, int(arity), template))
    source = "\n".join(sources.values())
    commands = set(re.findall(r"\\([A-Za-z]+)", source))
    style = (HERE / "felix.sty").read_text()
    defined = set(re.findall(r"\\(?:newcommand|renewcommand|NewDocumentCommand|RenewDocumentCommand)\{?\\([A-Za-z]+)", style))
    # Typed logical constants have no brace arguments, even when their
    # lexicon also supplies notation for fully applied terms.
    constants = set(re.findall(r"\$\s*\\([A-Za-z]+)\s*:\s*(?:\\Set|\\Prop|\()", source))
    lines = ["% Generated by generate.py from library/lexicon.tsv and source spellings."]
    for command in sorted(commands - defined):
        marker = ALIASES.get(command, command)
        candidates = rows.get(marker, [])
        if not candidates:
            candidates = [row for key, values in rows.items() if normalize(key) == normalize(marker) for row in values]
        if command in constants:
            candidates = [row for row in candidates if row[1] == 0]
            if not candidates:
                lines.append("\\newcommand{\\" + command + r"}{\operatorname{" + command + "}}")
                continue
        if len(candidates) > 1 and not all(row[0] == "structop" for row in candidates):
            # Historical lexicon rows may have a different arity. Count the
            # actual brace arguments at the first source occurrence.
            match = re.search(r"\\" + command + r"(?![A-Za-z])", source)
            tail = source[match.end():].lstrip()
            arity = 0
            while tail.startswith("{"):
                depth = 0
                for index, char in enumerate(tail):
                    if char == "{" and (index == 0 or tail[index - 1] != "\\"):
                        depth += 1
                    elif char == "}" and tail[index - 1] != "\\":
                        depth -= 1
                    if depth == 0:
                        tail = tail[index + 1:].lstrip()
                        break
                else:
                    raise ValueError(f"Unclosed argument for {command}")
                arity += 1
            candidates = [row for row in candidates if row[1] == arity]
        if not candidates:
            continue  # Standard LaTeX commands; other syntax belongs in felix.sty.
        if all(row[0] == "structop" for row in candidates):
            forms = {arity: mathml(ET.fromstring("<math>" + template + "</math>"))
                     for _, arity, template in candidates}
            explicit = forms[1]
            implicit = forms.get(0, explicit.replace("#1", ""))
            lines.append("\\ProvideDocumentCommand{\\" + command + r"}{o}{\IfNoValueTF{#1}{"
                         + implicit + "}{" + explicit + "}}")
        elif len(candidates) == 1:
            category, arity, template = candidates[0]
            body = mathml(ET.fromstring("<math>" + template + "</math>"))
            if category == "relation":
                body = r"\mathrel{" + body + "}"
            lines.append("\\ProvideDocumentCommand{\\" + command + "}{" + "m" * arity + "}{" + body + "}")
        else:
            raise ValueError(f"Ambiguous lexicon mapping for {command}: {candidates}")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if generated files are stale")
    args = parser.parse_args()
    sources = source_closure()
    files = {
        "library-inputs.tex": "% Generated by generate.py; dependencies precede their importers.\n"
        + "".join(r"\input{../library/" + name + "}\n" for name in sources),
        "notation.tex": notation(sources),
    }
    for name, content in files.items():
        path = HERE / name
        if args.check:
            if not path.exists() or path.read_text() != content:
                raise SystemExit(f"Stale {path}; run python3 latex/generate.py")
        else:
            path.write_text(content)
    print(f"{'Checked' if args.check else 'Generated'} LaTeX export for {len(sources)} library files.")


if __name__ == "__main__":
    main()
