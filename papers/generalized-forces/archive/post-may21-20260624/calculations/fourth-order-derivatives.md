# Fourth-Order Response Derivatives

Source paper: `papers/generalized-forces/tex/main.tex`

The paper defines the exact-closure response hierarchy through third order:

```text
R_a     = D_a T_K
H_ab    = D_b D_a T_K
T_abc   = D_c D_b D_a T_K
```

for response directions

```text
q, u, A, Theta.
```

The natural fourth-order extension is

```text
Q_abcd := D_d T_abc = D_d D_c D_b D_a T_K.
```

Without commutation assumptions there are `4^4 = 256` ordered fourth
derivatives.  Under the same commuting-derivative convention used for the
symmetric second-response matrix, the fourth-order response tensor has

```text
binomial(4 + 4 - 1, 4) = binomial(7, 4) = 35
```

independent components.

## Symmetric Fourth-Order Blocks

```text
Q_qqqq
Q_qqqu
Q_qqqA
Q_qqqTheta

Q_qquu
Q_qquA
Q_qquTheta
Q_qqAA
Q_qqATheta
Q_qqThetaTheta

Q_quuu
Q_quuA
Q_quuTheta
Q_quAA
Q_quATheta
Q_quThetaTheta

Q_qAAA
Q_qAATheta
Q_qAThetaTheta
Q_qThetaThetaTheta

Q_uuuu
Q_uuuA
Q_uuuTheta
Q_uuAA
Q_uuATheta
Q_uuThetaTheta

Q_uAAA
Q_uAATheta
Q_uAThetaTheta
Q_uThetaThetaTheta

Q_AAAA
Q_AAATheta
Q_AAThetaTheta
Q_AThetaThetaTheta

Q_ThetaThetaThetaTheta
```

## Grouped Count

```text
pure sectors                  4
three-one mixed sectors       12
two-two mixed sectors         6
two-one-one mixed sectors     12
one-one-one-one sector        1
total                         35
```

## Second Variation Of The Hqq Slot

The Navier-Stokes source target singles out the second-configuration Hessian
slot

```text
H_qq = D_q D_q T_K.
```

Its symmetric second variations are the ten fourth-order blocks

```text
D_q D_q H_qq       = Q_qqqq
D_u D_q H_qq       = Q_qqqu
D_A D_q H_qq       = Q_qqqA
D_Theta D_q H_qq   = Q_qqqTheta

D_u D_u H_qq       = Q_qquu
D_A D_u H_qq       = Q_qquA
D_Theta D_u H_qq   = Q_qquTheta
D_A D_A H_qq       = Q_qqAA
D_Theta D_A H_qq   = Q_qqATheta
D_Theta D_Theta H_qq = Q_qqThetaTheta
```

These are the fourth-order objects most directly tied to the existing
`H_qq` source-provenance audit.

## Directional Fourth Derivative Formula

For a combined response direction

```text
delta = alpha_q q + alpha_u u + alpha_A A + alpha_Theta Theta,
```

the symmetric fourth directional derivative is

```text
D_delta^4 T_K =
  sum_{i+j+k+l=4}
    4!/(i! j! k! l!)
    alpha_q^i alpha_u^j alpha_A^k alpha_Theta^l
    Q_{q^i u^j A^k Theta^l}.
```

This is the coefficient form to use if the paper adds a fourth-response
Taylor expansion.

## Per-Block Fourth-Order Calculation

Let

```text
delta = aq q + au u + aA A + aT Theta.
```

Then each symmetric fourth-order block contributes to `D_delta^4 T_K` with
the multinomial coefficient shown below.  The multi-index is ordered as

```text
(q,u,A,Theta).
```

The column `as Hessian variation` records the lower second-response block whose
second variation gives the fourth-order block.  This is the concrete test for
whether the block is genuinely new: after closure identities are imposed, the
listed second variation either survives as a new response datum or reduces to
lower response blocks.

| Block | Multi-index | Contribution to `D_delta^4 T_K` | As Hessian variation |
| --- | --- | --- | --- |
| `Q_qqqq` | `(4,0,0,0)` | `aq^4 Q_qqqq` | `D_qD_q H_qq` |
| `Q_qqqu` | `(3,1,0,0)` | `4 aq^3 au Q_qqqu` | `D_uD_q H_qq` |
| `Q_qqqA` | `(3,0,1,0)` | `4 aq^3 aA Q_qqqA` | `D_AD_q H_qq` |
| `Q_qqqTheta` | `(3,0,0,1)` | `4 aq^3 aT Q_qqqTheta` | `D_ThetaD_q H_qq` |
| `Q_qquu` | `(2,2,0,0)` | `6 aq^2 au^2 Q_qquu` | `D_uD_u H_qq` |
| `Q_qquA` | `(2,1,1,0)` | `12 aq^2 au aA Q_qquA` | `D_AD_u H_qq` |
| `Q_qquTheta` | `(2,1,0,1)` | `12 aq^2 au aT Q_qquTheta` | `D_ThetaD_u H_qq` |
| `Q_qqAA` | `(2,0,2,0)` | `6 aq^2 aA^2 Q_qqAA` | `D_AD_A H_qq` |
| `Q_qqATheta` | `(2,0,1,1)` | `12 aq^2 aA aT Q_qqATheta` | `D_ThetaD_A H_qq` |
| `Q_qqThetaTheta` | `(2,0,0,2)` | `6 aq^2 aT^2 Q_qqThetaTheta` | `D_ThetaD_Theta H_qq` |
| `Q_quuu` | `(1,3,0,0)` | `4 aq au^3 Q_quuu` | `D_uD_u H_qu` |
| `Q_quuA` | `(1,2,1,0)` | `12 aq au^2 aA Q_quuA` | `D_AD_u H_qu` |
| `Q_quuTheta` | `(1,2,0,1)` | `12 aq au^2 aT Q_quuTheta` | `D_ThetaD_u H_qu` |
| `Q_quAA` | `(1,1,2,0)` | `12 aq au aA^2 Q_quAA` | `D_AD_A H_qu` |
| `Q_quATheta` | `(1,1,1,1)` | `24 aq au aA aT Q_quATheta` | `D_ThetaD_A H_qu` |
| `Q_quThetaTheta` | `(1,1,0,2)` | `12 aq au aT^2 Q_quThetaTheta` | `D_ThetaD_Theta H_qu` |
| `Q_qAAA` | `(1,0,3,0)` | `4 aq aA^3 Q_qAAA` | `D_AD_A H_qA` |
| `Q_qAATheta` | `(1,0,2,1)` | `12 aq aA^2 aT Q_qAATheta` | `D_ThetaD_A H_qA` |
| `Q_qAThetaTheta` | `(1,0,1,2)` | `12 aq aA aT^2 Q_qAThetaTheta` | `D_ThetaD_Theta H_qA` |
| `Q_qThetaThetaTheta` | `(1,0,0,3)` | `4 aq aT^3 Q_qThetaThetaTheta` | `D_ThetaD_Theta H_qTheta` |
| `Q_uuuu` | `(0,4,0,0)` | `au^4 Q_uuuu` | `D_uD_u H_uu` |
| `Q_uuuA` | `(0,3,1,0)` | `4 au^3 aA Q_uuuA` | `D_AD_u H_uu` |
| `Q_uuuTheta` | `(0,3,0,1)` | `4 au^3 aT Q_uuuTheta` | `D_ThetaD_u H_uu` |
| `Q_uuAA` | `(0,2,2,0)` | `6 au^2 aA^2 Q_uuAA` | `D_AD_A H_uu` |
| `Q_uuATheta` | `(0,2,1,1)` | `12 au^2 aA aT Q_uuATheta` | `D_ThetaD_A H_uu` |
| `Q_uuThetaTheta` | `(0,2,0,2)` | `6 au^2 aT^2 Q_uuThetaTheta` | `D_ThetaD_Theta H_uu` |
| `Q_uAAA` | `(0,1,3,0)` | `4 au aA^3 Q_uAAA` | `D_AD_A H_uA` |
| `Q_uAATheta` | `(0,1,2,1)` | `12 au aA^2 aT Q_uAATheta` | `D_ThetaD_A H_uA` |
| `Q_uAThetaTheta` | `(0,1,1,2)` | `12 au aA aT^2 Q_uAThetaTheta` | `D_ThetaD_Theta H_uA` |
| `Q_uThetaThetaTheta` | `(0,1,0,3)` | `4 au aT^3 Q_uThetaThetaTheta` | `D_ThetaD_Theta H_uTheta` |
| `Q_AAAA` | `(0,0,4,0)` | `aA^4 Q_AAAA` | `D_AD_A H_AA` |
| `Q_AAATheta` | `(0,0,3,1)` | `4 aA^3 aT Q_AAATheta` | `D_ThetaD_A H_AA` |
| `Q_AAThetaTheta` | `(0,0,2,2)` | `6 aA^2 aT^2 Q_AAThetaTheta` | `D_ThetaD_Theta H_AA` |
| `Q_AThetaThetaTheta` | `(0,0,1,3)` | `4 aA aT^3 Q_AThetaThetaTheta` | `D_ThetaD_Theta H_ATheta` |
| `Q_ThetaThetaThetaTheta` | `(0,0,0,4)` | `aT^4 Q_ThetaThetaThetaTheta` | `D_ThetaD_Theta H_ThetaTheta` |

## Per-Block Meaningfulness Audit

The table below applies the five source questions to each block.  The entries
mean:

```text
I = can introduce a new invariant
C = can introduce a new sector coupling
O = can introduce a new obstruction
P = can project to a downstream observable
S = can supply an independent stability coefficient
G = probably generated unless closure/symmetry leaves a nonzero quotient class
```

| Block | Audit |
| --- | --- |
| `Q_qqqq` | `I,P,S` — quartic configuration stability/curvature of the `q` sector. |
| `Q_qqqu` | `C,P,G` — transport modulation of cubic configuration response. |
| `Q_qqqA` | `C,P,G` — phase modulation of cubic configuration response. |
| `Q_qqqTheta` | `C,O,P,G` — radial modulation of cubic configuration response. |
| `Q_qquu` | `C,P,S` — paired configuration/transport quartic stability block. |
| `Q_qquA` | `C,O,P,G` — phase-transport modulation of `H_qq`. |
| `Q_qquTheta` | `C,O,P,G` — transport-radial modulation of `H_qq`. |
| `Q_qqAA` | `C,P,S` — paired configuration/phase quartic stability block. |
| `Q_qqATheta` | `C,O,P` — phase-radial correction to the `H_qq` source slot. |
| `Q_qqThetaTheta` | `I,C,O,P,S` — radial second variation of `H_qq`; one of the main fourth-order targets. |
| `Q_quuu` | `C,P,G` — configuration modulation of transport cubic response. |
| `Q_quuA` | `C,O,P,G` — phase correction to configuration/transport response. |
| `Q_quuTheta` | `C,O,P,G` — radial correction to configuration/transport response. |
| `Q_quAA` | `C,O,P,G` — phase-pair correction to configuration/transport response. |
| `Q_quATheta` | `I,C,O,P` — full four-sector coupling; no lower-order all-sector analogue. |
| `Q_quThetaTheta` | `C,O,P,G` — radial-pair correction to configuration/transport response. |
| `Q_qAAA` | `C,P,G` — configuration modulation of phase cubic response. |
| `Q_qAATheta` | `C,O,P,G` — radial correction to configuration/phase-pair response. |
| `Q_qAThetaTheta` | `C,O,P,G` — phase plus radial-pair correction to configuration response. |
| `Q_qThetaThetaTheta` | `C,O,P,G` — configuration modulation of radial cubic response. |
| `Q_uuuu` | `I,P,S` — quartic transport stability/inertia response. |
| `Q_uuuA` | `C,P,G` — phase modulation of transport cubic response. |
| `Q_uuuTheta` | `C,O,P,G` — radial modulation of transport cubic response. |
| `Q_uuAA` | `C,P,S` — paired transport/phase quartic stability block. |
| `Q_uuATheta` | `C,O,P,G` — transport-pair with phase-radial mixed correction. |
| `Q_uuThetaTheta` | `C,O,P,S` — transport/radial quartic stability block. |
| `Q_uAAA` | `C,P,G` — transport modulation of phase cubic response. |
| `Q_uAATheta` | `C,O,P,G` — transport with phase-pair/radial mixed correction. |
| `Q_uAThetaTheta` | `C,O,P,G` — transport/phase correction to radial-pair response. |
| `Q_uThetaThetaTheta` | `C,O,P,G` — transport modulation of radial cubic response. |
| `Q_AAAA` | `I,P,S` — quartic phase/gauge-sector stability response. |
| `Q_AAATheta` | `C,O,P,G` — radial modulation of cubic phase response. |
| `Q_AAThetaTheta` | `I,C,O,P,S` — paired phase/radial nonlinear response; main gauge-gravity quartic block. |
| `Q_AThetaThetaTheta` | `C,O,P,G` — phase modulation of radial cubic response. |
| `Q_ThetaThetaThetaTheta` | `I,P,S` — pure radial quartic closure response; main dark/metric nonlinear candidate. |

## Closure-Quotient Survival Audit

This audit uses the following quotienting convention:

```text
exact closure quotient
  = quotient by coordinate/gauge presentation,
    finite closure symmetry,
    shared scalar normalization,
    selected CH2 identities,
    and downstream projection invisibility.
```

The result column means:

```text
new        survives as a likely independent fourth-order response target
conditional survives only after a charged/oriented/sector-selected projection
generated  may be nonzero, but is expected to be determined by lower closure data
scalar-killed killed in branch-background scalar averages, though not necessarily
              in local charged response channels
```

| Block | Closure-quotient result | Reason |
| --- | --- | --- |
| `Q_qqqq` | `generated` | Pure configuration quartic data is a stability correction unless the source proves a new `q`-sector invariant beyond `H_qq`. |
| `Q_qqqu` | `generated` | Transport modulation of `H_qq`; no new quotient class without a distinct transport defect support. |
| `Q_qqqA` | `conditional / scalar-killed` | Single phase insertion is invisible in scalar branch averages unless a charged or oriented phase sector is selected. |
| `Q_qqqTheta` | `generated` | Radial modulation of configuration response; expected to reduce through the selected `CH2` radial profile unless the metric projection is nonlinear. |
| `Q_qquu` | `generated` | Paired configuration/transport stability block; useful coefficient, but not a new sector after closure by itself. |
| `Q_qquA` | `conditional / scalar-killed` | Single phase insertion survives only in an oriented phase/transport channel. |
| `Q_qquTheta` | `conditional` | Transport-radial modulation of `H_qq`; survives if the closure-transport direction has nontrivial radial defect support. |
| `Q_qqAA` | `conditional` | Two phase insertions are gauge-neutral, but pure phase-pair effects must survive finite-sector projection after scalar normalization. |
| `Q_qqATheta` | `new / conditional` | Principal phase-radial correction to the `H_qq` source slot; scalar averages may kill a single `A`, but local source residuals can retain it. |
| `Q_qqThetaTheta` | `new` | Radial second variation of the `H_qq` slot; survives the quotient if the projected `H_qq` damping/source structure is not completely fixed by lower `CH2` data. |
| `Q_quuu` | `generated` | Mostly transport cubic modulation by configuration; no new sector class by itself. |
| `Q_quuA` | `conditional / scalar-killed` | Single phase insertion, retained only in selected charged/oriented transport channels. |
| `Q_quuTheta` | `conditional` | Transport-radial correction; survives if `u` carries genuine closure-defect support. |
| `Q_quAA` | `conditional` | Gauge-neutral phase pair with configuration/transport; survives after finite-sector projection only if not scalar-normalization trace. |
| `Q_quATheta` | `new` | Full `q,u,A,Theta` coupling.  This is the cleanest all-sector fourth-order quotient class if the single `A` is interpreted as a local response channel rather than a scalar average. |
| `Q_quThetaTheta` | `conditional` | Configuration/transport response modulated by radial pair; survives if transport defect and radial load do not reduce to lower blocks. |
| `Q_qAAA` | `conditional / scalar-killed` | Odd phase-sector cubic is killed in neutral scalar averages unless finite-sector cubic invariants or oriented charged channels are selected. |
| `Q_qAATheta` | `conditional` | Gauge-neutral phase pair plus radial direction; survives if finite phase sector and radial projection both remain after normalization. |
| `Q_qAThetaTheta` | `conditional` | Single phase insertion with radial pair; local charged/radiative channel may retain it, scalar branch average likely kills it. |
| `Q_qThetaThetaTheta` | `generated` | Configuration modulation of radial cubic response; expected to be generated by lower radial profile data unless a new radial metric projection is introduced. |
| `Q_uuuu` | `generated` | Quartic transport stability/inertia; meaningful as coefficient, not new physics without a nontrivial transport-defect quotient. |
| `Q_uuuA` | `conditional / scalar-killed` | Single phase insertion in transport cubic response; selected charged transport channel required. |
| `Q_uuuTheta` | `conditional` | Transport cubic modulated by radial load; survives only for genuine transported closure defects. |
| `Q_uuAA` | `conditional` | Gauge-neutral phase pair with transport pair; possible response coefficient after finite-sector projection. |
| `Q_uuATheta` | `conditional` | Transport-pair plus phase-radial correction; survives in transported charged/radial sectors. |
| `Q_uuThetaTheta` | `conditional` | Transport/radial quartic stability; survives if transport defects are not quotient-trivial. |
| `Q_uAAA` | `conditional / scalar-killed` | Odd phase-sector cubic with transport; requires finite-sector cubic/oriented charged data. |
| `Q_uAATheta` | `conditional` | Gauge-neutral phase pair plus transport/radial coupling; possible selected-sector response. |
| `Q_uAThetaTheta` | `conditional` | Transported phase-radial response; survives in local charged/radial channels, not neutral scalar average. |
| `Q_uThetaThetaTheta` | `conditional` | Transport modulation of radial cubic response; survives only with nontrivial transported radial defect support. |
| `Q_AAAA` | `conditional / generated` | Quartic phase-sector coefficient; survives finite-sector projection if it is not pure gauge/trace, but may be lower-data generated. |
| `Q_AAATheta` | `conditional / scalar-killed` | Odd phase-sector cubic with radial load; killed in scalar averages unless finite-sector cubic or oriented channel is selected. |
| `Q_AAThetaTheta` | `new` | Gauge-neutral phase pair coupled to radial pair; strongest phase/radial nonlinear quotient survivor. |
| `Q_AThetaThetaTheta` | `conditional / scalar-killed` | Single phase insertion into radial cubic response; local radiative/radial channel may retain it, neutral scalar average likely kills it. |
| `Q_ThetaThetaThetaTheta` | `generated / conditional` | Pure radial quartic is nonzero as ordinary profile data, but is independent only if metric/dark projection introduces radial nonlinearity not fixed by the exact `CH2` profile. |

### Surviving New-Physics Shortlist

Under this quotient audit, the strongest fourth-order survivors are:

```text
Q_quATheta
Q_AAThetaTheta
Q_qqThetaTheta
Q_qqATheta
```

with

```text
Q_ThetaThetaThetaTheta
```

kept as a generated-but-important radial self-response unless the dark/metric
projection proves an extra radial nonlinearity not already forced by the exact
`CH2` profile.

## Branch-Averaged Metric Coupling

For the scalar metric-projection coupling

```text
G_K(q,u,A,Theta)
```

the analogous fourth derivatives are

```text
G_abcd := partial_d partial_c partial_b partial_a G_K.
```

If the exact-normalized measure `mu_*` is fixed with respect to the response
directions, then

```text
partial_abcd barG_K = <G_abcd>_{mu_*}.
```

If `mu_*` varies with the same response parameters, additional derivative
terms from the measure variation must be included; those are not determined by
the present generalized-forces paper.
