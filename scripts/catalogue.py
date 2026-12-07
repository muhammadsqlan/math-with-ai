"""Build the GitHub result table and Lean report from the research catalogue."""
import argparse
import json
from collections import Counter
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/muhammadsqlan/math-with-ai"
SITE = "https://muhammadsqlan.github.io/math-with-ai/"
NAME = "Math with AI"
INTRO = ("Proofs, counterexamples, and partial results in combinatorics and graph theory, "
         "with reproducible checks and Lean 4 formalizations.")
LABEL = {"full": "Formalized stated result", "partial": "Partial formalization",
         "none": "No public formalization"}
ICON = {"full": "✅", "partial": "🟡", "none": "⬜"}


def load_records():
    records = json.loads((ROOT / "catalog.json").read_text(encoding="utf-8"))
    for record in records:
        status = record["lean_status"]
        if status not in LABEL or bool(record["lean_files"]) != (status != "none"):
            raise ValueError(f"Inconsistent Lean status for {record['id']}")
        if status != "none" and (not record["lean_scope"] or
                                 record["lean_evidence"] not in record["lean_files"]):
            raise ValueError(f"Missing Lean evidence for {record['id']}")
    status_order = {"full": 0, "partial": 1, "none": 2}
    return sorted(records, key=lambda record: status_order[record["lean_status"]])


def readme_cell(record):
    number = record["id"] if record["id"].isdigit() else "Nov"
    folder = Path(record["path"]).parent.as_posix()
    return f"**{number}.** [{record['title']}]({folder}/) | {ICON[record['lean_status']]}"


def readme(records):
    counts = Counter(r["lean_status"] for r in records)
    lines = [
        "# Math with AI", "", INTRO, "",
        "Curated by [@muhammadsqlan](https://github.com/muhammadsqlan). "
        "Each entry credits the original problem and prior results where the sources identify them.", "",
        f"[Search the collection]({SITE}) · [Full catalogue](CONTENTS.md) · "
        "[Verification](docs/verification.md) · [Lean status](docs/lean-status.md) · [History](HISTORY.md)", "",
        "## Results", "",
        "| Problem | Lean verification status | Problem | Lean verification status |",
        "| :--- | :---: | :--- | :---: |",
    ]
    middle = (len(records) + 1) // 2
    for i, record in enumerate(records[:middle]):
        right = readme_cell(records[i + middle]) if i + middle < len(records) else " | "
        lines.append(f"| {readme_cell(record)} | {right} |")
    lines += ["", f"**{len(records)} entries.** ✅ {counts['full']} formalized stated results · "
              f"🟡 {counts['partial']} partial formalizations · ⬜ {counts['none']} without a public formalization.",
              "", "Entries are grouped by Lean status. Numbers are Open Math research identifiers. The November studies have descriptive identifiers. "
              "The [Lean report](docs/lean-status.md) gives the scope and source for each status.", "",
              "## Verification", "",
              "The archive includes written arguments, audit reports, Lean sources and exact computations. "
              "The [verification guide](docs/verification.md) gives the replay commands. "
              "Each result page links to the available evidence and literature.", "",
              "[Machine-readable catalogue](catalog.json) · [Citation](CITATION.cff) · "
              "[Site design credits](site/README.md)", ""]
    return "\n".join(lines)


def lean_report(records):
    counts = Counter(r["lean_status"] for r in records)
    lines = ["# Lean status", "",
             "A status applies to the statement on the result page. A finite witness can therefore have a complete "
             "formalization while a broader conjecture remains open.", "",
             "| Lean status | Entries | Scope |", "| --- | ---: | --- |",
             f"| ✅ Formalized stated result | {counts['full']} | The public Lean source covers the stated result in its specified model. |",
             f"| 🟡 Partial formalization | {counts['partial']} | Lean covers a component, a conditional implication or a restricted case. |",
             f"| ⬜ No public formalization | {counts['none']} | The catalogue has no replayable Lean proof for this entry. Some notes contain a specification or report an earlier check. |", "",
             "Continuous integration rebuilds the [recovered Lean proofs](verification.md#replay-the-recovered-proofs) "
             "and the [33-module November project](verification.md#rebuild-the-november-lean-project). "
             "Archive notes below describe earlier reports whose proof files are unavailable here.", ""]
    for status in LABEL:
        lines += ["## " + LABEL[status], ""]
        if status == "none":
            lines += ["| Result | Archive record |", "| --- | --- |"]
            for r in records:
                if r["lean_status"] == status:
                    note = r.get("lean_archive_note", "No Lean proof or successful run was located in the available material.")
                    lines.append(f"| [{r['id']}. {r['title']}](../{r['path']}) | {note} |")
        else:
            lines += ["| Result | What Lean checks | Evidence |", "| --- | --- | --- |"]
            for r in records:
                if r["lean_status"] == status:
                    scope = " ".join(filter(None, [r["lean_scope"], r.get("lean_archive_note")]))
                    lines.append(f"| [{r['title']}](../{r['path']}) | {scope} | "
                                 f"[Lean](../{r['lean_evidence']}) · [Notes](../{r['reading']}) |")
        lines.append("")
    return "\n".join(lines)


def indexes(records):
    return {"README.md": readme(records), "docs/lean-status.md": lean_report(records)}


def check_indexes(records):
    for name, content in indexes(records).items():
        if (ROOT / name).read_text(encoding="utf-8") != content:
            raise ValueError(f"{name} is out of date with catalog.json")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write the indexes into a new location")
    args = parser.parse_args()
    entries = load_records()
    if args.output:
        for name, content in indexes(entries).items():
            target = args.output / name
            target.parent.mkdir(exist_ok=True, parents=True)
            with target.open("x", encoding="utf-8") as f:
                f.write(content)
    else:
        check_indexes(entries)
