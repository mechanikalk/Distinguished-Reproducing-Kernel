"""Check the saved evidence without invoking Lean or accessing a parent archive."""
from collections import Counter
import gzip
import json
import re
import sys

sys.dont_write_bytecode = True
import replay_search as r


def checksums():
    files = set("Audit.lean Search.lean README.md check_search.py replay_search.py "
                "provenance.json original-audit.json.gz forbidden.txt closure.json.gz "
                "search-audit.json search-replay.log".split())
    checks = r.read("SHA256SUMS").splitlines()
    r.require(len(checks) == len(files), "manifest count")
    for name, line in zip(sorted(files), checks):
        content = (r.HERE / name).read_bytes()
        r.require(line == r.sha(content) + "  " + name, "checksum for " + name)


def sources():
    text = r.read("Search.lean")
    r.require(not re.search(r"\b(?:axiom|sorry|admit|unsafe|native_decide|classical|opaque|partial|extern)\b",
                            text), "unsupported source directive")
    inventory = json.loads(r.read("provenance.json"))
    headers = []
    for row in inventory:
        path = row["path"]
        r.require(re.fullmatch(r"[0-9a-f]{64}", row["file_sha256"]), path)
        r.require(len(row["ranges"]) == len(row["section_sha256"]), "source ranges")
        for (i, j), digest in zip(row["ranges"], row["section_sha256"]):
            head = f"-- Source {path} {i}-{j}"
            headers.append(head)
            block = text.split(head+"\n",1)[1].splitlines()[:j-i+1]
            r.require(r.sha("\n".join(block).encode()) == digest, head)
        if path == "Concise/ConstructiveScopeCompleteness.lean":
            r.require(row["ranges"] == [[8,23],[254,259],[280,315]], "exclude old proofs")
    r.require(headers == re.findall(r"^-- Source .*", text, re.M), "source slice inventory")
    r.require(len(inventory) == 14, "source files")
    r.require(r.read("Audit.lean").count("mkEmptyEnvironment 0") == 1, "fresh kernel")


def evidence():
    d = json.loads(r.read("search-audit.json"))
    raw = gzip.decompress((r.HERE / "closure.json.gz").read_bytes())
    r.require(d["closure_sha256"] == r.sha(raw), "closure hash")
    r.require(d["input_sha256"] == r.sha(r.source().encode()), "exact Lean input")
    r.require(d["original_audit_sha256"] == r.ORIGINAL and d["parent_sha256"] == r.PRODUCT,
              "audit inputs")
    r.require(d["imports"] == d["trust"] == 0 and d["newly_proved"] == [] and
              d["control_rejected"] is True and "version 4.29.1," in d["lean"], "configuration")
    r.require(r.read("search-replay.log").splitlines() == [
              "'" + n + "' does not depend on any axioms" for n in r.ROOTS] +
              ["Corrupted proof rejected"], "axiom log and negative control")
    expected = [[n, alias, r.JOINT + "bs_" + family + "_" + n.rsplit(".",1)[1], expr]
                for n, alias, expr in r.targets() for family in ("return", "local")]
    r.require(d["matches"] == expected and len(expected) == 4, "exact historical expressions")
    c = json.loads(raw)
    imports = set(c["source_imports"])
    external = ("Mathlib", "Drk", "Batteries")
    r.require("ReturnProdLine" in imports and not any(m.startswith(external) for m in imports),
              "source imports")
    entries = c["entries"]
    names = [n for n, _, _ in entries]
    generated = set(d["generated"])
    r.require(len(names) == len(set(names)) == d["declarations"] == 8539 and
              len(generated) == len(d["generated"]) == 112 and not generated.intersection(names)
              and len(names)+len(generated) == d["checked"] == 8651, "kernel census")
    counts = Counter(k for _, _, k in entries)
    r.require(counts == Counter(theorem=6308, definition=1869, constructor=185,
                                inductive=144, recursor=33) and counts["theorem"] == d["proofs"],
              "kinds of declarations")
    owners = set(r.read("forbidden.txt").splitlines())
    banned = ["sorryAx","propext","Quot.sound","Classical.choice","Lean.ofReduceBool","Lean.ofReduceNat"]
    banned.extend(n for n, _, _ in r.targets())
    allowed = imports | {"Search"}
    for n, module, _ in entries:
        r.require(module not in owners and module in allowed, "owner of " + n)
        r.require(not n.startswith("Mathlib.") and (not n.startswith("Drk.") or module=="Search"),
                  "external dependency " + n)
        r.require(all(n != b and not n.startswith(b+".") for b in banned), "excluded " + n)
    r.require([k for k, _ in c["closures"]] == r.ROOTS ==
              [x["name"] for x in d["rows"]], "theorem inventory")
    covered = set()
    for (root, indices), row in zip(c["closures"], d["rows"]):
        r.require(indices == sorted(set(indices)) and indices[0] >= 0 and indices[-1] < len(entries),
                  "closure indices")
        deps = {names[i] for i in indices}
        covered.update(deps)
        r.require(root in deps and row["closure_size"] == len(deps) and row["signature"] and
                  row["axioms"] == [], root)
        r.require(r.JOINT+"hr_lpo" in deps, "LPO")
        if root.endswith("bs_scope_decide"):
            continue
        for n in (r.JOINT+"hr_search",r.JOINT+"rv_radial_cost",r.SC+"scClean_build",
                  r.JOINT+"bs_scope_decide", r.JOINT+"bs_search_both"):
            r.require(n in deps, "missing supplier " + n)
        local = "local" in root.rsplit(".",1)[1]
        r.require((r.JOINT+"pm_local_iff" in deps) == local, "local route")
        if not local:
            r.require(not any(n.startswith(("Concise.FieldModel.","Concise.ClaudeModel.")) for n in deps),
                      "field model on direct route")
        if root.endswith("bs_search_record"):
            r.require(r.JOINT+"po_fold" in deps, "recording")
    r.require(covered == set(names), "extra declarations outside transitive closures")


def main():
    checksums()
    sources()
    evidence()
    print("Saved evidence verified for eight conditional search results. Four historical tails "
          "match. No unconditional historical credit.")


if __name__ == "__main__":
    main()
