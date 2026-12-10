"""Check the source snapshot, statement contracts and axiom reports."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import tomllib
from lean_lex import spans, token_hash, self_test
ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
if not __debug__:
    raise SystemExit("Run Python without optimisation.")

def load(name):
    return json.loads((ROOT/name).read_text())

def validate():
    self_test()
    expected = {}
    for line in (ROOT/"verification/files.sha256").read_text().splitlines():
        digest,name = line.split("  ",1)
        p = ROOT/name
        assert p.resolve().is_relative_to(ROOT) and p.is_file() and not p.is_symlink()
        assert hashlib.sha256(p.read_bytes()).hexdigest() == digest,name
        expected[name] = digest
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*") if p.is_file()
              and not any(x in {".lake",".git","__pycache__"} for x in p.relative_to(ROOT).parts)}
    assert actual == set(expected)|{"verification/files.sha256"}
    assert not (ROOT/".github").exists()
    ledger = load("verification/lean-sources.json")
    assert set(ledger) == {p for p in actual if p.endswith(".lean")}
    cfg = load("comparators/comparator.json")
    assert set(cfg["permitted_axioms"]) == ALLOWED
    assert not cfg.get("definition_names") and cfg["enable_nanoda"] is True
    challenge = "comparators/"+cfg["challenge_module"].replace(".","/")+".lean"
    solution = "comparators/"+cfg["solution_module"].replace(".","/")+".lean"
    assert challenge != solution
    holes = []
    for name,info in ledger.items():
        text = (ROOT/name).read_text()
        assert hashlib.sha256(text.encode()).hexdigest() == info["sha256"]
        assert token_hash(text) == info["executable_token_sha256"],name
        for kind,value in spans(text):
            if kind == "identifier" and value in {"sorry","admit","axiom","sorryAx"}:
                holes.append((name,value))
        if name.startswith("CauchyMoments"):
            assert not re.search(r"(?m)^(?:public )?import ComparatorChecks\.",text),name
    assert len(holes) == len(cfg["theorem_names"]) == 18
    assert all(p == challenge and word == "sorry" for p,word in holes)
    entries = load("verification/statements.json")["statements"]
    assert {s["declaration"] for s in entries} == set(cfg["theorem_names"])
    for entry in entries:
        short = entry["declaration"].split(".")[-1]
        for file in [challenge,solution]:
            match = re.search(r"^theorem "+short+r"\b([\s\S]*?) := by",(ROOT/file).read_text(),re.M)
            assert match,(file,short)
            assert token_hash("theorem "+short+match[1]) == entry["signature_token_sha256"]
    config = tomllib.loads((ROOT/"lakefile.toml").read_text())
    assert config["defaultTargets"] == ["CauchyMoments"]
    assert {l["name"]:l.get("srcDir",".") for l in config["lean_lib"]} == {
        "CauchyMoments":".","ComparatorChecks.Challenge":"comparators",
        "ComparatorChecks.Solution":"comparators"}
    source = load("verification/source.json")
    assert (ROOT/"lean-toolchain").read_text().strip() == source["lean"]
    packages = load("lake-manifest.json")["packages"]
    for p in packages:
        assert p["type"] == "git" and re.fullmatch("[0-9a-f]{40}",p["rev"])
        assert p["url"].startswith("https://github.com/")
        assert p["url"].split("/")[3] in {"leanprover","leanprover-community"}
    assert [{k:p[k] for k in ["name","url","rev"]} for p in packages] == source["external_packages"]
    assert source["local_packages"] == []
    for name,entry in load("verification/evidence/archival-hashes.json").items():
        assert hashlib.sha256((ROOT/"verification/evidence"/name).read_bytes()).hexdigest() == entry["sha256"]
    print(f"PASS: {len(actual)} files, {len(ledger)} Lean sources, 18 statement contracts, exact dependency pins")

def axioms(path):
    log = path.read_text()
    assert not re.search(r"\b(?:error|warning):",log)
    reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    ledger = load("verification/statements.json")
    expected = set(ledger["all_public_library_exports"])
    expected.update(s["declaration"] for s in ledger["statements"])
    assert {name for name,_ in reports} == expected
    for name,values in reports:
        assert {v.strip() for v in values.split(",") if v.strip()} <= ALLOWED,name
    print(f"PASS: {len(expected)} axiom closures")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--axiom-log",type=Path)
    args = parser.parse_args()
    validate()
    if args.axiom_log:
        axioms(args.axiom_log)
