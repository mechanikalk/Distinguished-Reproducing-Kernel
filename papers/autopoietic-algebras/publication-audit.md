# Publication audit

## Status

The manuscript has been rewritten from the original quaternionic-axiom paper
into a compact-dual constructor paper. The original source is preserved as
`tex/main_quaternionic.tex`.

## Mathematical issues found and repaired

| Initial issue | Repair in the manuscript |
|---|---|
| "A2 edge gluing" did not encode nonadjacent commutators. | Defined rank-two local assembly through the full Chevalley--Serre presentation, including commuting nonedge relations. |
| A graph picture was being treated as a Lie-algebra construction. | Distinguished the assembly graph (recipe) from the local relation seed and explicitly disclaimed free amalgamation. |
| "Positive-definite generalized Cartan matrix" was ambiguous for nonsymmetric types. | Defined finite type through a positive diagonal symmetrizer \(D\) with \(DA\) symmetric positive definite. |
| Orbit folding could interchange \(B_n\) and \(C_n\). | Used orbit averages and derived \(a^\sigma_{OP}=-E(O,P)/|P|\); displayed all four folding matrices. |
| The rank-one Euler discussion incorrectly suggested that every one-parameter subgroup of a compact torus is periodic. | Replaced it with the full exponential/cocharacter lattice and noted that irrational one-parameter subgroups may be dense. |
| Root type was being conflated with a global compact group. | Added simply connected compact integration, torus factors, and finite central quotients. |
| Central quotients were treated independently in torus and semisimple factors. | Allowed finite central subgroups that mix both factors, including the \(U(n)\) construction. |
| The CH2/CP2 pair was implicitly asked to supply every real form. | Made the compact theorem primary and isolated conjugate-linear involution/Satake data as an additional decorated extension. |
| Real Lie algebra and connected global group were conflated. | Added the universal integration and closed discrete central quotient theorem. |
| Quaternionic language risked applying to the whole \(U(2)\) action. | Proved quaternionic type only for the derived \(SU(2)\) stabilizer and stated that the central \(U(1)\) need not commute with \(J\). |
| The proposed scope reached arbitrary Lie groups. | Stated the nonreductive, disconnected, and infinite-dimensional boundary explicitly. |

## Claim classification

### Proved directly in the paper

- the marked \(A_2\), \(A_1\), \(U(1)\), and \(\mathbb C^2\) data of the
  CH2/CP2 compact dual;
- the rank-one exponential-lattice comparison;
- minimality of \(A_2\) among connected finite rank-two interaction seeds;
- rank-two local reconstruction from the Chevalley--Serre relations;
- the four finite fold calculations;
- quaternionic type of the tangent doublet.

### Classical theorems invoked with references

- Cartan compact duality for symmetric spaces;
- classification of finite root systems;
- Chevalley--Serre reconstruction;
- the structure theorem for connected compact Lie groups;
- classification of semisimple real forms by Satake data;
- classification of connected integrations by discrete central quotients.

### Deliberately not claimed

- that the two manifolds are topologically identical;
- that the geometric pair literally contains every Lie group;
- that the assembly graph is generated without input;
- that the CH2/CP2 pair selects every real form;
- that arbitrary solvable radicals or disconnected groups follow from the
  reductive constructor.

## Publication positioning

The result is a rigorous structural synthesis of classical classification
theorems. It should be submitted and described as an expository or conceptual
Lie-theoretic constructor theorem, not as a new classification of Lie groups.
Its original content is the exact constructor category, the relative
minimality theorem, and the identification of its seed with the marked
CH2/CP2 compact-dual datum.

## Build verification

- Engine: `pdfLaTeX`
- Passes: repeated until cross-references and citations were stable
- Undefined references: none
- Undefined citations: none
- Overfull boxes: none
- Underfull boxes: none
- Rendered pages: 9
- Visual inspection: all pages checked for clipping, overlap, broken glyphs,
  and table/matrix legibility
