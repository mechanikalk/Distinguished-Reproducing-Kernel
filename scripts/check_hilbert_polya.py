#!/usr/bin/env python3
"""Audit the unchanged paper roots and the isolated Hilbert-Polya additions."""
from pathlib import Path, PurePosixPath
import re
import sys
import lean_check_runner as runner

ROOT = Path(__file__).resolve().parents[1]
BASELINE_MODULE_NAME = runner.module_name


def research_module_name(path):
    """Extend only the path whitelist; preserve the baseline audit engine."""
    p = PurePosixPath(path)
    if p.parts and p.parts[0] == 'checks':
        return BASELINE_MODULE_NAME(path)
    if (p.suffix != '.lean' or len(p.parts) != 2 or p.parts[0] != 'hp_checks'
            or any(not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', part)
                   for part in p.with_suffix('').parts)):
        raise runner.AuditError(f'Not a research check module path: {path}')
    return '.'.join(p.with_suffix('').parts)


def targets():
    paths = [ROOT/'checks/PaperChecks.lean', *sorted((ROOT/'hp_checks').glob('*.lean'))]
    result = []
    for path in paths:
        source = path.read_text()
        requests = re.findall(r'(?m)^#print axioms ([A-Za-z_][A-Za-z_0-9\'.]*)$', source)
        commands = re.findall(r'(?m)^\s*#print\s+axioms\b.*$', source)
        if not requests or len(commands) != len(requests) or len(requests) != len(set(requests)):
            raise ValueError(f'Invalid or duplicate axiom requests in {path}')
        result.append((str(path.relative_to(ROOT)), len(requests)))
    return result


if __name__ == '__main__':
    try:
        selected = targets()
    except ValueError as exc:
        print(exc, file=sys.stderr)
        raise SystemExit(1)
    # This process-local adapter allows the isolated research check namespace.
    # Compilation, source rehashing, warning handling, trace parsing and the
    # allowed-axiom set remain the unchanged paper runner's implementation.
    runner.module_name = research_module_name
    raise SystemExit(runner.main(ROOT, selected, {'propext', 'Classical.choice', 'Quot.sound'}))
