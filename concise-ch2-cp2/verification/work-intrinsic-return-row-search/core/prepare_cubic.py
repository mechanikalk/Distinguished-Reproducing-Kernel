"""Copy the original coefficient problem exactly into the isolated checker."""
from prepare import HERE, C, declarations, require, sha
import argparse

def source():
    blocks=['import ExactChecker','set_option autoImplicit false\nset_option genInjectivity false']
    for module,lo,hi,extra in (
            ('CompactCubicCore',20,50,''),
            ('CubicCheckerCore',109,274,'open CompactCubicCore\nuniverse u')):
        raw=(C/(module+'.lean')).read_bytes()
        piece='\n'.join(raw.decode().splitlines()[lo-1:hi])
        names=declarations(piece)
        blocks.append(f'/- Concise/{module}.lean, lines {lo} to {hi}.\n   Input SHA-256 {sha(raw)} -/')
        blocks.append('namespace Concise.'+module)
        if extra:blocks.append(extra)
        blocks.append(piece)
        blocks.append('\n'.join('#print axioms '+n for n in names))
        blocks.append('end Concise.'+module)
    return '\n\n'.join(blocks)+'\n'

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    p=HERE/'CubicData.lean'
    text=source()
    if args.write:p.write_text(text)
    require(p.read_text()==text,'out of date CubicData.lean')
    print('Matched the historical finite cubic problem and its coefficient certificate.')
