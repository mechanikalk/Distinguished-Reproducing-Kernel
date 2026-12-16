"""Rebuild only the symmetry review in a fresh directory against the concise checkpoints."""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
PROJECT = (Path(os.environ["CONCISE_CH2_CP2"]).expanduser().resolve()
           if "CONCISE_CH2_CP2" in os.environ else
           next((p / "concise-ch2-cp2" for p in HERE.parents
                 if (p / "concise-ch2-cp2/verification").is_dir()), None))
SYS = Path(os.environ.get("CONTACT_LEAN_ROOT", str(
    Path.home() / ".elan/manual-toolchains/lean-4.29.1-direct"))).expanduser().resolve()
LEAN = SYS / "bin/lean"
GROUPS = (("GeometricTests", "AllStructure", "MovingReturn", "WitnessedDifference", "LiveDomain"),
          ("ResponseSymmetry",), ("ExactCounterexample", "OneSwap", "ClassicalResult"))
MODULES = sum(GROUPS, ())
SHA = {
    "comparison-range": "95ef8bf8d711b31873058aded43b8cc9a7d58a650ee871e7ef67ad84332e2e6d",
    "retained-state": "ebd83aa5236f8a87c807a950714da693b31bd378e368a66fb8252734e65b42f4",
    "temperature-return": "13864f6791f9188fb5f76d6c2b90636a3529161949e47e4cd4ef64d15527407c",
    "return-energy": "53a6301ee1b0fc61c54f24f422c0b5d2317772774d7d13e6f00f87508af16b55",
    "contact-recovery": "d214899d363614d041e46665bf6f1ad437cae1289abf17bc40b1d28ada336fcf",
}
REPORT = re.compile(r"^'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])$", re.M)


def require(ok, what):
    if not ok:
        raise RuntimeError(what)


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def dependencies():
    require(PROJECT is not None, "Set CONCISE_CH2_CP2 to the compiled concise checkout.")
    base = PROJECT / "verification"
    first = base / "work-intrinsic-comparison-range"
    require(LEAN.is_file(), "Set CONTACT_LEAN_ROOT to the Lean 4.29.1 installation directory.")
    for name, pin in SHA.items():
        folder = base / ("work-intrinsic-" + name)
        cp = folder / "checkpoint.json"
        require(sha(cp) == pin, f"Changed checkpoint {cp}")
        ck = json.loads(cp.read_text())
        for item, digest in ck["local_files"].items():
            require(sha(folder / item) == digest, f"Changed input {folder / item}")
    require(sha(LEAN) == json.loads((first / "checkpoint.json").read_text())["compiler"],
            "Unexpected Lean binary")
    for item, digest in json.loads((HERE / "artifacts.json").read_text()).items():
        require(sha(base / item) == digest, f"Changed artifact {item}")
    recorded = (first / "lean_path.txt").read_text().strip().split(os.pathsep)
    old = Path(recorded[0]).parents[1]
    paths = [str(first)]
    for p in map(Path, recorded):
        if p.is_relative_to(old):
            paths.append(str(PROJECT / p.relative_to(old)))
        elif p.parts[-2:] == ("lib", "lean"):
            paths.append(str(SYS / "lib/lean"))
        else:
            raise RuntimeError(f"Unexpected path {p}")
    return list(dict.fromkeys(paths))


def check():
    paths = dependencies()
    require(set(HERE.glob("*.lean")) == {HERE / (m + ".lean") for m in MODULES}, "Module inventory")
    with tempfile.TemporaryDirectory(prefix="exact-symmetry-") as tmp:
        env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "ELAN", "LAKE"))}
        env.update(LEAN_SYSROOT=str(SYS), LEAN_PATH=os.pathsep.join([tmp, *paths]), LEAN_NUM_THREADS="1")

        def build(m):
            src = HERE / (m + ".lean")
            code = src.read_text()
            require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", code), m)
            dest = Path(tmp) / src.name
            dest.write_text(code)
            cmd = [str(LEAN), "-DwarningAsError=true", "-R", tmp, "-o", m + ".olean", dest.name]
            result = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            require(result.returncode == 0, result.stdout)
            reports = REPORT.findall(result.stdout)
            expected = re.findall(r"^#print axioms (\S+)", code, re.M)
            require(len(reports) == len(expected) > 0, result.stdout)
            require(set(re.findall(r"^theorem (\S+)", code, re.M)) <= set(expected),
                    f"Unreported theorem in {m}")
            for (name, axioms), short in zip(reports, expected):
                require(name.endswith("." + short), name)
                allowed = {"propext", "Classical.choice", "Quot.sound"} if m == "ClassicalResult" else set()
                require({s.strip() for s in axioms.split(",") if s.strip()} <= allowed, name)
            print(f"Checked {m} ({len(reports)} reports)", flush=True)
            return result.stdout

        reports = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            for group in GROUPS:
                reports.extend(pool.map(build, group))
        return "".join(reports)


if __name__ == "__main__":
    output = check()
    require(output == (HERE / "axioms.txt").read_text(), "Saved reports differ from this build")
    results = REPORT.findall(output)
    print(f"PASS {len(MODULES)} modules, {len(results)} reports, "
          f"{sum(not a for _, a in results)} with no axioms")
