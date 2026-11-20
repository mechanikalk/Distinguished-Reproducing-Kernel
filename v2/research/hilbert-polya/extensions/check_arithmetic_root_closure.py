"""Recheck ArithmeticRootClosure against the original paper's Lean project."""

import os
from pathlib import Path
import subprocess
import tempfile


EXTENSIONS = Path(__file__).resolve().parent
FPL = EXTENSIONS.parents[3]
PAPER = FPL / 'papers' / 'riemann-hypothesis'
SPECTRAL = PAPER / 'spectral-compatibility-proof-v2'
SOURCES = [
    SPECTRAL / 'SpectralCompatibility.lean',
    PAPER / 'root-packet-proof' / 'lean' / 'KernelRootConstruction.lean',
    *(SPECTRAL / f'{name}.lean' for name in (
        'AlgebraicClosure', 'ExactKernelReproduction', 'KernelGeneratedAction',
        'RootScalarClosure', 'ArithmeticKernelReturn', 'TwoSidedClosure',
    )),
    EXTENSIONS / 'ArithmeticRootClosure.lean',
]


def main():
    # The paper modules live outside Lake's module roots. Build their external
    # imports with the paper's pins, then check each original source in order.
    dependencies = sorted({
        line.split()[1]
        for source in SOURCES for line in source.read_text().splitlines()
        if line.startswith(('import Mathlib.', 'import Drk.'))
    })
    subprocess.run(['lake', 'build', *dependencies], cwd=FPL, check=True)
    lake_path = subprocess.check_output(
        ['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=FPL, text=True).strip()
    with tempfile.TemporaryDirectory(prefix='rh-root-closure-') as build:
        env = {**os.environ, 'LEAN_PATH': build + os.pathsep + lake_path}
        for source in SOURCES:
            out = Path(build) / (source.stem + '.olean')
            subprocess.run(['lean', '-DwarningAsError=true', '-R', str(source.parent),
                            '-o', str(out), str(source)], cwd=FPL, env=env, check=True)


if __name__ == '__main__':
    main()
