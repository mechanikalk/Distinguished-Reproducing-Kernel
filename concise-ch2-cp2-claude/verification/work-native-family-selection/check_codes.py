"""Evaluate the encoded numerical sampler tests on independent Lean inputs."""
from pathlib import Path
import subprocess
import tempfile

from check_entrypoint import R, W, LEAN, ENTRY, environment, read, require

EXAMPLES = """
import NativeIncidenceSolution
open Concise.NativeProbeChecker
open Concise.NativeUniquePairCodecs.Tokens
open Concise.NativeCubicCertificate (standard)
#eval [0,1,2,5,15,30].map fun n => raw (problemCode n) evidenceCode
#eval [0,1,2,5,15,30].map fun n => raw (problemCode n) (encode evidenceWire (0,270,28,2,180))
#eval [0,1,2,5,15,30].map fun n => raw (encode problemWire (n+2,0,n+1,standard)) evidenceCode
#eval [raw 0 0, raw evidenceCode (problemCode 0), raw (problemCode 0) 0]
#eval raw (problemCode 0) (encode evidenceWire (0,540,54,4,360))
"""


def main():
    result = read(W / "builds" / ENTRY.stem / "0001/result.json")
    with tempfile.TemporaryDirectory(dir=W) as tmp:
        src = Path(tmp) / "CheckSamplingCodes.lean"
        src.write_text(EXAMPLES)
        completed = subprocess.run([str(LEAN), "-DwarningAsError=true", "-R", tmp, str(src)],
                                   cwd=R, env=environment(result["LEAN_PATH"]), check=True,
                                   text=True, stdout=subprocess.PIPE)
    good = "[true, true, true, true, true, true]"
    bad = "[false, false, false, false, false, false]"
    require(completed.stdout.strip().splitlines() == [good, bad, bad, "[false, false, false]", "true"],
            completed.stdout)
    print("PASS  22 raw checker cases including malformed, altered, truncated and rescaled inputs")


if __name__ == "__main__":
    main()
