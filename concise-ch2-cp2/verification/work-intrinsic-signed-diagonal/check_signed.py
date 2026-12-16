"""Check the signed diagonal files offline. Add --pack to archive checked sources and evidence.

For a new kernel run use replay_signed.py. For an independent check of any
additional upstream types, run signed_inventory.py with the Lean installation.
"""
import argparse
import json
import re
import zipfile
from signed_inventory import ROOT, PREVIOUS, STATE, index, markdown, require, sha


def read(path):
    return json.loads((ROOT/path).read_bytes())


def check():
    audit = read('signed-audit.json')
    closure = read('signed-closure.json')
    # Reconstruct the inventory offline, reusing only the supplementary imported types.
    require(closure == index(audit, cached=closure['terms']), 'closure or historical comparison')
    with zipfile.ZipFile(ROOT/'ContactSelection.zip') as z:
        prior = json.loads(z.read(PREVIOUS+'contact-audit.json'))
        expected = {f for f in prior['sources'] if f.endswith('.lean')}
        require(expected == {f[len(PREVIOUS):] for f in z.namelist() if f.endswith('.lean')},
                'inherited sources')
        for name in ('lean.sh','lean_path.txt'):
            require(z.read(PREVIOUS+name) == (ROOT/name).read_bytes(), name)
        require(audit['prior_names'] == prior['prior_names']+len(prior['declared_roots']),
                'previous roots')
    with zipfile.ZipFile(ROOT/'JointAdjoints.zip') as z:
        imports = json.loads(z.read('work-intrinsic-joint-adjoints/joint-imports.json'))
        require(not imports['mathlib'] and not any(n.startswith('Mathlib') for n in imports['modules']),
                'recorded upstream imports')
        require(imports['root_imports']==['import TurnAdjoint','import GrowthModel','import Lean'],
                'combined imports')

    log = (ROOT/'signed-replay.log').read_text().splitlines()
    proofs = audit['proofs']
    owners = set(audit['owners'])
    terms = set(audit['terms'])
    require(log[0] == 'Combined input '+audit['replay_input'], 'replay digest')
    require('Corrupted proof rejected' in log, 'negative control')
    require(set(audit['excluded']) == set((ROOT/'forbidden.txt').read_text().split())
            and not owners.intersection(audit['excluded']), 'exclusions')
    require(not any(n.startswith(('Mathlib','Drk')) for n in terms|owners), 'forbidden dependency')
    checks = audit['memberships']
    require(len(checks)==3 and all(s.startswith(f'Verified {proofs} ') and s in log for s in checks)
            and all(any(label in s for s in checks)
                    for label in ('first-step','finite-depth','verified-bit')), 'recordings')

    rows = {r['name']:r for r in audit['rows']}
    require(set(rows) == set(audit['declared_roots']) == {t['root'] for t in audit['traces']}
            and len(rows) == len(audit['traces']) == len(audit['declared_roots'])
            and all(set(t['local']) <= rows.keys() for t in audit['traces']), 'dependency roots')
    require(audit['mixed'] in rows and audit['support'] in rows, 'selected roots')
    script = (ROOT/'replay_signed.py').read_text()
    groups = re.findall(r"^fresh\s*=\s*'([^']+)'\.split", script, re.M)
    require(groups, 'missing module list')
    modules = groups[-1].split()
    builds = read('signed-modules.json')
    require(set(modules) == {r['module'] for r in rows.values()} == builds.keys()
            and len(modules) == len(builds) and not set(modules).intersection(imports['modules']),
            'independent module set')
    require(f"Verified {len(rows)} declarations including {audit['theorems']} theorem roots in "
            f"{len(modules)} modules" in log, 'logged roots')
    require(f"Replayed {len(terms)} submitted declarations with {proofs} proofs and "
            f"{audit['generated']} additional recursors" in log, 'logged replay')
    require(any(f"Checked {audit['checked']} declarations at trust level zero." in line for line in log),
            'logged trust level')
    available = {name[:-5].replace('/','.') for name in expected}
    available.update(('TurnAdjoint','GrowthModel'))
    for mod in modules:
        name = mod+'.lean'
        require(name not in expected, 'replaced source '+name)
        src = (ROOT/name).read_text()
        parents = re.findall(r'^import (\S+)', src, re.M)
        require(parents and set(parents)<=available, 'import order '+mod)
        available.add(mod)
        expected.add(name)
        declarations = re.findall(r'^(def|theorem) (sd_\w+)', src, re.M)
        names = sorted(STATE+'Joint.'+n for _,n in declarations)
        require(names == sorted(n for n,r in rows.items() if r['module']==mod) == builds[mod]['names']
                and sorted(n for _,n in declarations)==sorted(re.findall(r'^#print axioms (\w+)',src,re.M))
                and all(rows[STATE+'Joint.'+n]['is_theorem'] == (k=='theorem') for k,n in declarations)
                and builds[mod]['sha256']==audit['sources'][name], 'independent build '+mod)
    sources = set(audit['sources'])
    require(expected == {n for n in sources if n.endswith('.lean')} ==
            {str(p.relative_to(ROOT)) for p in ROOT.rglob('*.lean')}, 'Lean files')
    require({'ContactSelection.zip','replay_signed.py'} <= sources, 'provenance')
    require((ROOT/'signed-inventory.md').read_text() == markdown(audit,closure), 'proposition index')
    print(f"{len(modules)} modules, {len(rows)} declarations. Verified saved evidence for "
          f"{proofs} proofs in {len(terms)} submitted declarations.")
    return sorted(sources | set(prior['sources']) | {
        'check_signed.py','verify_signed.py','signed-modules.json','signed_inventory.py',
        'signed-audit.json','signed-replay.log','signed-closure.json','signed-inventory.md',
        'SIGNED.md','lean.sh','lean_path.txt'})


def pack(paths):
    dest = ROOT/'SignedDiagonal.zip'
    folder = 'work-intrinsic-signed-diagonal/'
    with zipfile.ZipFile(dest,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=7) as z:
        for f in paths:
            z.write(ROOT/f,folder+f)
    with zipfile.ZipFile(dest) as z:
        require(z.namelist()==[folder+f for f in paths], 'archive paths')
        for f in paths:
            require(z.read(folder+f)==(ROOT/f).read_bytes(), 'archive mismatch '+f)
    print(f"Verified {len(paths)} files in {dest.name}. SHA256 {sha(dest.read_bytes())}")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pack',action='store_true')
    args = parser.parse_args()
    files = check()
    if args.pack:
        pack(files)
