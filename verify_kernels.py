"""Replay the named results of one project using the checkers bundled with Lean.

After building, run "lake env python3 ../verify_kernels.py" from 45/ or 15/.
The export includes the dependencies of the selected theorems. It is temporary.
The checkers run one at a time. No packages outside the standard library are used.
"""
from pathlib import Path
import json
import re
import subprocess
import tempfile


ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def requested_theorems():
    """Cross-check the list in the log with the actual #print commands."""
    log = Path("verification.txt").read_text(encoding="utf-8")
    names = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
    printed = [name for path in Path(".").glob("*.lean") for name in re.findall(
        r"^#print axioms (\S+)", path.read_text(encoding="utf-8"), re.M)]
    if not names or len(names) != len(set(names)) or len(printed) != len(names):
        raise ValueError("The theorem list needs to be checked against this revision.")
    for name in printed:
        if sum(x.endswith("." + name) for x in names) != 1:
            raise ValueError("Ambiguous or missing name: " + name)
    return sorted(names)


def inspect_export(path, expected):
    """Read the declaration names and axioms in the actual Lean 4.36 export."""
    names = {0: ""}
    theorems, axioms = set(), set()
    with path.open("rb") as source:
        for line in source:
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
                continue
            row = json.loads(line)
            if "in" in row:
                part = row.get("str", row.get("num"))
                prefix = names[part["pre"]]
                suffix = str(part.get("str", part.get("i")))
                names[row["in"]] = (prefix + "." if prefix else "") + suffix
            elif "thm" in row:
                theorems.add(names[row["thm"]["name"]])
            else:
                axioms.add(names[row["axiom"]["name"]])
    if set(expected) - theorems:
        raise ValueError("Missing theorems: " + str(set(expected) - theorems))
    if axioms - ALLOWED:
        raise ValueError("Unexpected axioms: " + str(axioms - ALLOWED))
    print(f"Found all {len(expected)} requested theorems. Axioms in the export: "
          + ", ".join(sorted(axioms)), flush=True)


def main():
    module = json.loads(Path("lake-manifest.json").read_text())["name"]
    if module not in ("OpenContexts45", "OpenContexts15"):
        raise ValueError("Start in the directory for Problem 45 or 15.")
    names = requested_theorems()
    with tempfile.TemporaryDirectory() as folder:
        export = Path(folder) / "theorems.ndjson"
        config = Path(folder) / "nanoda.json"
        with export.open("wb") as target:
            subprocess.run(["leanexport", module, "--", *names], stdout=target, check=True)
        inspect_export(export, names)
        config.write_text(json.dumps(dict(
            use_stdin=False, export_file_path=str(export), permitted_axioms=sorted(ALLOWED),
            unpermitted_axiom_hard_error=True, num_threads=2,
            nat_extension=True, string_extension=True)))
        for command in [
            ["leanchecker", "--from-export", export],
            ["leanchecker-paranoid", "--from-export", export],
            ["lean4lean", "--import", export],
            ["nanoda_bin", config],
            ["con-leche", export],
            ["con-ron", export],
        ]:
            subprocess.run(command, check=True)
            print(f"{command[0]} accepted the export.", flush=True)


if __name__ == "__main__":
    main()
