"""Bind only the two corrective entry points and their immutable predecessors."""
from pathlib import Path
import hashlib,json,sys
ROOT=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
HERE=Path(__file__).resolve().parent
PREDECESSOR=ROOT/'verification/work-calibration-bisector/mapping/metadata-aware'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(PREDECESSOR/'metadata_snapshot.py')=='8f7fc7f827dc1505a050cdd272d8c0dea700742714635f79103a3b8e7ae3c478'
sys.path.insert(0,str(PREDECESSOR))
from metadata_snapshot import check_metadata_review,check_original_snapshot,check_metadata_adjustment


def verify_predecessors():
    check_metadata_review(ROOT,PREDECESSOR,{
        'path':str((PREDECESSOR/'independent-metadata-review.json').relative_to(ROOT)),
        'sha256':'3409eceeccbb1417383d9ba6087ff2857be3a1db6505afe9b02a9d5ec1c13c85'})
    assert sha(ROOT/'verification/empty-inverse-finalizer/refresh_source_evidence.py')=='73b73bc858f63c258d76161e9c37dee992e1ae2c3f9c9e704a6ba7c3cb0db1ed'
    assert sha(ROOT/'scripts/check_source_ledger.py')=='3ead0404b5138dbbd547928c6dc66ad55076f6c58cc72b3fcc2f240e1fb2710e'


def check_correction_review(expected_sha):
    verify_predecessors()
    path=HERE/'independent-correction-review.json'
    assert sha(path)==expected_sha, 'Corrective independent review SHA differs'
    review=json.loads(path.read_text())
    assert review['status']=='passed-independent-mapping-schema-and-refresh-correction-review' and review['unresolved']==[]
    assert set(review['reviewed_sha256'])=={'apply_bisector_readouts_mapping.py','refresh_source_evidence.py','correction_guards.py'}
    assert all(sha(HERE/n)==h for n,h in review['reviewed_sha256'].items()), 'Corrective helper changed after review'
