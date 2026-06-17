# Claim Table: The Hodge (k,k) Locus as a Compact-Dual Self-Dual Class

Source TeX: `tex/main.tex`  Source PDF: `pdf/main.pdf`

## Role

Note (4pp), parallel to the BSD note. Karl: "Hodge is the same thing" -> verified the self-dual half
rigorously (option 2) THEN "can't we use the same strategy on BSD for algebraicity?" -> checked: yes it
transfers but RELOCATES algebraicity to the SAME open step as BSD. 4th conjunction-template instance
(RH, complexity/P-vs-NP, BSD, Hodge). Framing (Karl): DRK is the non-tautological logical ground; ALL
logical math is downstream of the closure datum, so these problems are statements on ONE substrate ->
solving them IS doing logical math on that substrate; the four-in-a-row is the substrate, not template
elasticity.

## Claims

| ID | Claim | Status |
| --- | --- | --- |
| HOD.1 | **Hodge condition = two halves:** (self-dual) class on the diagonal p=q of the (p,q) bigrading; (rational) defined over Q. Conjecture: such a class = Q-combo of algebraic-cycle classes. | definition |
| HOD.2 | **(p,q) grading = the J-bigrading** (upstream): Hodge decomp = eigen-decomp of complex structure J; calculus (p,q)=highest weights of SU(3) V_{p,q}; J (J^2=-1) = the SHARED stabilizer k=u(2) on both faces. Same J, same bigrading. | upstream (bigrade) |
| HOD.3 | **Scalar-band self-duality** (upstream, Invariants thm): contragredient V_{p,q}->V_{q,p}; V_{l,l} self-dual; fixed locus = diagonal p=q. | upstream (selfdual) |
| HOD.4 | **FORCED: the self-dual half.** The involution fixing Hodge (k,k) classes (complex conj H^{p,q}->H^{q,p} on the J-bigrading, fixed locus p=q) IS the contragredient (p,q)->(q,p), fixed locus = scalar band V_{l,l}. SAME J, SAME bigrading, SAME involution, SAME diagonal fixed locus. So (k,k) Hodge classes = self-dual classes of the compact-dual conjugation, FORCED not analogized. | theorem (forced) |
| HOD.5 | **Diagonal, not merely conj-real (the subtlety, cleared):** a real class in H^{p,q}+H^{q,p} (p!=q) is conj-fixed as a PAIR but NOT (k,k). (k,k) = DIAGONAL p=q. V_{l,l} = p=q=l exactly = diagonal, the STRONG (correct) condition. The match is to the right object. | remark (diagonal) |
| HOD.6 | **Rationality is natural on the compact face:** calculus bands have RATIONAL coefficients (zonal kernels, branching structure constants). 'Rational (k,k) class' = self-dual band defined over the calculus's rational structure. NOT an imported hypothesis. | remark (rational) |
| HOD.7 | **Hodge as compact-dual conjunction:** (CH2) rational (k,k) class = rational self-dual band on noncompact face; (CP2) algebraic-cycle classes = compact-face Gram realizations. IF compact-face realization = algebraic-cycle class, the rational self-dual class is algebraic (forced, one object). | conjecture (hodge) |

## Forced vs open (BSD strategy applied)

- FORCED: the self-dual=(k,k) half (HOD.4), airtight, a theorem of the calculus. Same status as BSD's
  rank-is-one-rank.
- BSD STRATEGY transfers to algebraicity: makes rationality natural (HOD.6) + converts 'construct the
  cycle' into 'identify Gram-realization with cycle-class'. BUT the calculus 'realization' = positive
  semidefiniteness = realized by POINTS/VECTORS in CP2 (linear algebra), NOT yet 'class of an algebraic
  SUBVARIETY'. So it RELOCATES algebraicity, doesn't close it.
- OPEN (ot:realize): 'compact-face Gram realization = algebraic cycle.' This is the SAME open step BSD
  reduces to ('det of node operator = L(E,s)'). Both conjectures: forced self-dual/rank half + ONE shared
  open realization step = 'compact-face realization = the genuine arithmetic-geometric object'.

## The unification (the actual result)

BSD and Hodge are the SAME conjunction: same forced half (self-dual = compact-face rank/class) + ONE
shared open step (compact-face realization = the arithmetic-geometric object: L-function determinant for
BSD, algebraic cycle for Hodge). Per the DRK-logical-ground framing this is EXPECTED: both are the same
substrate-level question (does a self-dual closure packet realize as the discrete arithmetic-geometric
object) in two clothes. The result is a theorem ABOUT the two problems (they share one open core), NOT a
solution of either.

## Honest status

CLAIMED: forced self-dual=(k,k) identification (HOD.4, theorem); reduction of algebraicity to the shared
open realization (HOD.7). NOT claimed: the Hodge conjecture. The genuinely-hard residue (Gram-realization
=> algebraic cycle) is the same open step as BSD's node realization -- likely the real content of both.
