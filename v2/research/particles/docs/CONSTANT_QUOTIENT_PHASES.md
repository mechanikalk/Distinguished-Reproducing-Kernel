# Removing the constant section: quotient and phase test

## Result and precise scope

Removing the invariant constant section does not turn the three nontrivial
four-cycle phases into three copies of the complete remaining matter carrier.
The actual quotient has complex dimension nine, with the inherited comparison
action on degrees 1, 2, and 3 of dimensions 2, 3, and 4. Opposite parity sectors
survive. The actual successor squared detects that parity, so the whole
quotient cannot have one uniform successor phase in an injective equivariant
realization by scalar functions on the existing full mode space.

The obstruction holds for every complex phase, not merely -1, i, and -i, and
for every content index type. It tests the same comparison action and actual
successor as the preceding phase-copy construction. It does not assert a
universal impossibility of physical generations under other source-derived
readouts or a different meaning of the generation label.

## An actual quotient of the existing representation

Let M be the original kernel-derived ten-dimensional section carrier and let
1_M be its already constructed constant section. The new carrier is exactly

    M_red = M / span_C{1_M}.

This is a quotient of the existing linear section representation. Its
readout is taken on the same admitted full modes; no change to admission is
used in the proof.

The constant line is proved invariant under the existing frame transport,
so the actual comparison representation descends to this quotient. The map
which retains the homogeneous blocks of positive degree is surjective and
has kernel exactly that constant line. This supplies an equivariant linear
identification

    M_red ≅ M_1 ⊕ M_2 ⊕ M_3,       dimensions 2 + 3 + 4 = 9.

No representation table or chosen state field is used as a premise. Each
nonconstant monomial is proved to survive the quotient. In particular, the
linear section z_0 and the quadratic section z_0^2 remain nonzero. The quotient
has no nonzero vectors invariant under the entire comparison group: that is
proved using the existing scalar-frame action. Thus the old invariant-constant
obstruction really is removed, while the parity obstruction below persists.

## The remaining obstruction comes from two actual successor steps

For every existing full mode m, its successor S satisfies

    S(m) = act(g(m),m),
    S²(m) = act(g(m)²,m),

where g(m) is the mode's generated carrier/frame return pair. Its frame
component squared is exactly -I. The matter action ignores the carrier
component, and transport by -I is the original section parity operator:

    parity|M_d = (-1)^d.

Consequently any comparison-equivariant linear observable realization L of
the reduced carrier obeys

    L([f])(S²m) = L([parity(f)])(m).

If the entire image is required to have a single successor phase zeta, then
it also obeys L([f])(S²m) = zeta² L([f])(m). Thus every block with
(-1)^d different from zeta² must be annihilated.

| Proposed successor phase | Forced annihilation | Minimum dimension annihilated |
| --- | --- | ---: |
| -1 | Odd degrees 1 and 3 | 6 |
| i or -i | Even degree 2 | 3 |

For an injective realization the surviving linear monomial would require
zeta²=-1, while the surviving quadratic monomial would require zeta²=1.
This contradiction proves that there is no whole reduced-matter copy in any
one successor-character space. Equivariance and the specified phase are the
properties of the proposed embedding being ruled out, not added physical
premises.

## The quotient's own four-cycle spectrum

The quotient of each admitted state's actual return is explicitly transported
to the retained nine monomial coordinates. The calculated dimensions are

| Phase | 1 | -1 | i | -i |
| --- | ---: | ---: | ---: | ---: |
| Before quotient | 2 | 2 | 3 | 3 |
| After quotient | 1 | 2 | 3 | 3 |

These are dimensions of the quotient's return eigenspaces, not ranks of
observable realizations or the dimensions of the degree blocks in the earlier
annihilation table.

The constant line removes one fixed direction only. A quadratic fixed
four-cycle direction remains; being fixed by this return is distinct from
being invariant under the entire comparison group. The nontrivial phase
multiplicities do not change and remain unequal.

## What remains valid from the earlier positive construction

The three equivalent eight-dimensional full-frame coefficient representations
in [PHASE_LABELLED_COPIES.md](PHASE_LABELLED_COPIES.md) still exist. Their
carrier conjugation action is different from the reduced section-matter
action considered here. Quotienting constants does not identify those
observable copies with this nine-dimensional matter quotient.

## Lean theorem map

- `MatterConstantQuotient`: actual quotient, descended action, monomial
  survival, positive-degree decomposition and dimension nine.
- `ModeCycleParity`: actual successor-square comparison bridge, derived
  section parity, and annihilation of incompatible parity vectors.
- `ReducedMatterPhaseObstruction`: degree-block parity, annihilation rule,
  and `not_realized_in_phase` for every complex phase.
- `ReducedCycleSectors`: quotient coefficient and actual-return bridges,
  exact remaining phase dimensions and unequal nontrivial blocks.

All results extend the standalone package. Frozen upstream sources and the
open manuscript are unchanged. Physical generation selection is not asserted.
