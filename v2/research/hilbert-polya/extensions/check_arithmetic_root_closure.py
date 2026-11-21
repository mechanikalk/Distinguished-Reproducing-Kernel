"""Check the joint-return extensions against the original paper and Selberg package."""

import os
import re
from pathlib import Path
import subprocess
import tempfile


EXTENSIONS = Path(__file__).resolve().parent
FPL = EXTENSIONS.parents[3]
PAPER = FPL / 'papers' / 'riemann-hypothesis'
SPECTRAL = PAPER / 'spectral-compatibility-proof-v2'
SELBERG = FPL / 'v2' / 'selberg-zeta'
SOURCES = [
    SPECTRAL / 'SpectralCompatibility.lean',
    PAPER / 'root-packet-proof' / 'lean' / 'KernelRootConstruction.lean',
    *(SPECTRAL / f'{name}.lean' for name in (
        'AlgebraicClosure', 'ExactKernelReproduction', 'KernelGeneratedAction',
        'RootScalarClosure', 'ArithmeticKernelReturn', 'TwoSidedClosure',
    )),
    EXTENSIONS / 'ArithmeticRootClosure.lean',
]
JOINT_EXTENSIONS = [
    EXTENSIONS / 'JointOrbitBoundedness.lean',
    EXTENSIONS / 'ReciprocalPacketGeometry.lean',
    EXTENSIONS / 'ChartOrbitGeometry.lean',
    EXTENSIONS / 'ReflectedRootBounds.lean',
    EXTENSIONS / 'ScatteringJointFixedPoint.lean',
]


def check_roots(source, output):
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    roots = set(re.findall(r'^#print axioms (\S+)$', source.read_text(), re.M))
    reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", output, re.M)
    theorems = {'CompactDualSpectrum.' + name for name in
                re.findall(r'^theorem (\w+)', source.read_text(), re.M)}
    if not roots or roots != theorems or len(reports) != len(roots) or {name for name, _ in reports} != roots:
        raise ValueError(f'Incomplete axiom audit for {source.name}')
    for name, axiom_list in reports:
        unexpected = {a.strip() for a in axiom_list.split(',') if a.strip()} - allowed
        if unexpected:
            raise ValueError(f'{name} depends on unexpected axioms {sorted(unexpected)}')


def main():
    # The paper modules live outside Lake's module roots. Build their external
    # imports with the paper's pins, then check each original source in order.
    dependencies = sorted({
        line.split()[1]
        for source in SOURCES for line in source.read_text().splitlines()
        if line.startswith(('import Mathlib.', 'import Drk.'))
    })
    subprocess.run(['lake', 'build', *dependencies], cwd=FPL, check=True)
    subprocess.run(['lake', 'build', 'SelbergZeta.ModularScatteringResonances'], cwd=SELBERG, check=True)
    lake_path = subprocess.check_output(
        ['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=FPL, text=True).strip()
    selberg_path = subprocess.check_output(
        ['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=SELBERG, text=True).strip()
    with tempfile.TemporaryDirectory(prefix='rh-root-closure-') as build:
        for source in [*SOURCES, *JOINT_EXTENSIONS]:
            paths = [build, lake_path]
            if source.name == 'ScatteringJointFixedPoint.lean':
                paths.insert(1, selberg_path)
            env = {**os.environ, 'LEAN_PATH': os.pathsep.join(paths)}
            out = Path(build) / (source.stem + '.olean')
            result = subprocess.run(['lean', '-DwarningAsError=true', '-R', str(source.parent),
                                     '-o', str(out), str(source)], cwd=FPL, env=env,
                                    text=True, stdout=subprocess.PIPE)
            print(result.stdout, end='', flush=True)
            result.check_returncode()
            if source.parent == EXTENSIONS:
                check_roots(source, result.stdout)


if __name__ == '__main__':
    main()
