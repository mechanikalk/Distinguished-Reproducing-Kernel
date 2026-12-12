"""Copy a frozen relative artifact inventory without changing its manifest."""
from pathlib import Path
import argparse
import hashlib
import json
import shutil

R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()


def preserve(manifest, destination, expected):
    manifest = manifest.resolve()
    destination = destination.resolve()
    assert manifest.is_file() and not manifest.is_symlink() and sha(manifest) == expected
    assert destination.resolve().is_relative_to((R / 'verification').resolve())
    data = json.loads(manifest.read_text())
    inventory = data['files']
    if isinstance(inventory, list):
        records = inventory
    else:
        records = [{'path': p, 'sha256': h} for p, h in inventory.items()]
    assert len({r['path'] for r in records}) == len(records)
    sources = [(manifest, destination / manifest.name, expected)]
    for record in records:
        rel = Path(record['path'])
        assert not rel.is_absolute() and '..' not in rel.parts
        source = manifest.parent / rel
        assert source.is_file() and not source.is_symlink() and sha(source) == record['sha256'], rel
        if 'bytes' in record:
            assert source.stat().st_size == record['bytes']
        sources.append((source, destination / rel, record['sha256']))
    rows = []
    for source, target, digest in sources:
        if target.exists():
            assert not target.is_symlink() and sha(target) == digest, target
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
        rows.append({'original_path': str(source), 'path': str(target.relative_to(R)), 'sha256': digest})
    out = destination / 'relocation.json'
    text = json.dumps({'manifest_sha256': expected, 'files': rows}, indent=2) + '\n'
    if out.exists():
        assert out.read_text() == text
    else:
        out.write_text(text)
    return {'destination': str(destination.relative_to(R)), 'preserved_files': len(rows),
            'manifest_sha256': expected, 'relocation_sha256': sha(out)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('manifest', type=Path)
    parser.add_argument('destination', type=Path)
    parser.add_argument('expected_sha256')
    args = parser.parse_args()
    print(json.dumps(preserve(args.manifest, args.destination, args.expected_sha256), indent=2))
