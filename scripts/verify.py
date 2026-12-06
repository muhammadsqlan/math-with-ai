"""Validate the research catalog, historical Lean sources, and selected exact checks."""
import hashlib
import json
import subprocess
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SOURCE_ROOT = ROOT / "lean" / "november-2026"
MEDIA_EXTENSIONS = {
    ".mp4", ".m4v", ".mov", ".webm", ".mkv", ".avi", ".wav", ".mp3",
    ".m4a", ".flac", ".zip", ".tar", ".gz", ".xz",
}


def checked_path(relative):
    path = (ROOT / relative).resolve()
    if not path.is_relative_to(ROOT) or not path.is_file():
        raise ValueError(f"Missing or invalid catalog path: {relative}")
    return path


def verify_catalog(records):
    seen = set()
    for record in records:
        identifier = record["id"]
        if identifier in seen:
            raise ValueError(f"Duplicate record {identifier}")
        seen.add(identifier)
        landing = checked_path(record["path"]).read_text(encoding="utf-8")
        if landing.splitlines()[0] != "# " + record["title"]:
            raise ValueError(f"Title mismatch for {identifier}")
        checked_path(record["reading"])
        for source in record["lean_files"]:
            if checked_path(source).suffix != ".lean":
                raise ValueError(f"Invalid Lean source for {identifier}: {source}")
        for check in record["checks"]:
            if checked_path(check).suffix != ".py":
                raise ValueError(f"Invalid Python check: {check}")
    directories = {p.name for p in (ROOT / "results").iterdir() if p.is_dir()}
    if seen != directories:
        raise ValueError(f"Catalog and result folders differ: {seen ^ directories}")
    print(f"{len(records)} catalog entries checked.", flush=True)


def verify_receipt():
    receipt = json.loads((SOURCE_ROOT / "RECEIPT.json").read_text(encoding="utf-8"))
    for module in receipt["modules"]:
        path = checked_path(str((SOURCE_ROOT / module["source"]).relative_to(ROOT)))
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        if digest != module["sha256"] or module["exit_code"] != 0:
            raise ValueError(f"Lean receipt or source mismatch: {path.name}")
    print(f"{len(receipt['modules'])} archived Lean module hashes matched.", flush=True)


def check_media():
    tracked = subprocess.run(
        ["git", "-C", str(ROOT), "ls-files", "-z"], capture_output=True
    )
    if tracked.returncode == 0 and tracked.stdout:
        names = [Path(s.decode()) for s in tracked.stdout.split(b"\0") if s]
    else:
        names = [p.relative_to(ROOT) for p in ROOT.rglob("*")
                 if p.is_file() and ".git" not in p.relative_to(ROOT).parts]
    media = [str(p) for p in names if p.suffix.lower() in MEDIA_EXTENSIONS]
    if media:
        raise ValueError(f"Unexpected media or archive files: {media}")


def main():
    records = json.loads((ROOT / "catalog.json").read_text(encoding="utf-8"))
    verify_catalog(records)
    check_media()
    verify_receipt()
    count = 0
    for record in records:
        for name in record["checks"]:
            path = checked_path(name)
            print(f"\nOpen Math {record['id']} · {record['title']}", flush=True)
            subprocess.run([sys.executable, "-B", str(path)], cwd=path.parent, check=True)
            count += 1
    print(f"\n{count} mathematical checks passed.", flush=True)


if __name__ == "__main__":
    main()

