import RowsTurnRoots

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsTurn
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
open Release RayCycle
open NativeIncidenceDiagram (Area)

variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable {D H T : X → X → Prop}
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {r s m n l g : X}

/-- Transport to a negative gives skewness against every image. -/
theorem rows_turn_chain_skew (law : ReturnsAt K e f o) (tr : Transport K D)
    (uz : D u z) (xz : IntrinsicSum (Links K) x z o) (yv : D y v)
    (uy : Projective.pairing (Links K) e u y a) (xv : Projective.pairing (Links K) e x v b) :
    Plus (Links K) e f a b o := by
  have p := law.spine
  have probes := (law.source.transport_probes D).mp tr
  have zv := (probe_pair p (probes.2.2 uz yv) _).mp uy
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin uy.1 xv.1
  exact pair_unique p (add_first p (negate_reverse p xz) zv xv sum) (pair_zero_left p v) ▸ sum

/-- For a transport of the returned table the half-turn square
    gives the full skew-adjoint law on arbitrary mixed pairs. -/
theorem rows_turn_skew (law : ReturnsAt K e f o) (tr : Transport K D)
    (sq : SquaresTo K D (HalfTurn (Links K))) (xu : D x u) (yv : D y v)
    (uy : Projective.pairing (Links K) e u y a) (xv : Projective.pairing (Links K) e x v b) :
    Plus (Links K) e f a b o := by
  obtain ⟨z,uz⟩ := tr.1 u
  exact rows_turn_chain_skew law tr uz (rows_turn_square_chain law sq xu uz) yv uy xv

/-- A transported pair of unit marks with area minus one has
    second column given by the adjoints of the second coordinate
    and the negative first coordinate of the first column. -/
theorem rows_turn_columns (law : ReturnsAt K e f o) (tr : Transport K D)
    (da : D e a) (db : D f b) (neg : Plus (Links K) e f e t o)
    (ar : Area (Links K) e f a b t) (ga : Grid (Links K) e f i j a) :
    ∃ l m n, Plus (Links K) e f i l o ∧ Adjoint (Links K) e f j m ∧
      Adjoint (Links K) e f l n ∧ Grid (Links K) e f m n b := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  have op := Seed.moves p.incidence p.moves
  have flip {r s t : X} (h : Plus (Links K) e f r s t) := op.commute p.origin h
  obtain ⟨l,il⟩ := op.solve p.origin ga.1 (zero_axis p.origin)
  obtain ⟨m,jm⟩ := adjoint_exists p ga.2.1
  obtain ⟨n,ln⟩ := adjoint_exists p ((p.incidence.projective_plus p.moves _ _ _).mpr il).2.1
  obtain ⟨u,gu⟩ := p.incidence.make p.moves jm.1 ln.1
  obtain ⟨_,ij⟩ := p.product ga.1 ga.2.1
  obtain ⟨_,jl⟩ := p.product ga.2.1 ln.radial
  have au := pair_grid p ga gu (jm.reverse p) (ln.reverse p) ij jl
    (p.left_dist il (ab ij) jl (p.times_zero_right ga.2.1))
  obtain ⟨c,d,gb⟩ := p.cover b
  obtain ⟨_,id'⟩ := p.product ga.1 gb.2.1
  obtain ⟨_,jc⟩ := p.product ga.2.1 gb.1
  obtain ⟨_,dl⟩ := p.product gb.2.1 ln.radial
  have diff := (area_by_columns p ga gb id' jc t).mp ar
  have sum := p.left_dist il (ab id') dl (p.times_zero_right gb.2.1)
  have bu := pair_grid p gb gu (jm.reverse p) (ln.reverse p) (ab jc) dl
    (flip (cancel_offset p (flip sum) (flip (cancel_offset p neg (flip diff)))))
  obtain ⟨_,_,ub,_⟩ := pair_value p u b
  obtain rfl := adjoint_unique p (pair_hermitian p bu ub) (adjoint_unit p)
  have d := Transport.links tr
  obtain ⟨_,bb,ab'⟩ := axes_norm p d da db anc
  have row := axes_same p d da db (square_zero_flip p au) ub (square_zero_flip p ab') bb
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gu gb row
  exact ⟨_,_,_,il,jm,ln,gb⟩

/-- Reversing the marked area and squaring to the negative on just
    the first mark already gives centrality on every row. -/
theorem rows_turn_local_centre (law : ReturnsAt K e f o) (tr : Transport K D)
    (da : D e a) (db : D f b) (az : D a z) (ez : IntrinsicSum (Links K) e z o)
    (neg : Plus (Links K) e f e t o) (ar : Area (Links K) e f a b t) : CentralMotion K D := by
  have p := law.spine
  obtain ⟨i,j,ga⟩ := p.cover a
  obtain ⟨l,m,n,il,jm,ln,gb⟩ := rows_turn_columns law tr da db neg ar ga
  obtain ⟨ae,af⟩ := slot_axes p ga
  obtain ⟨_,_,eb,_⟩ := pair_value p e b
  obtain rfl := adjoint_unique p (pair_hermitian p (slot_axes p gb).1 eb) (jm.reverse p)
  obtain rfl := p.pin (p.double_zero ⟨o,p.origin,rows_turn_chain_skew law tr az ez db af eb⟩)
  obtain rfl := adjoint_unique p jm (adjoint_zero p)
  obtain ⟨_,_,ea,_⟩ := pair_value p e a
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin il (rows_turn_chain_skew law tr az ez da ae ea)
  obtain rfl := adjoint_unique p ln ((pair_hermitian p ae ea).reverse p)
  apply (rows_turn_central_iff law tr da db).mpr
  exact (rows_turn_coincide p).mpr (p.incidence.strip _ _ _ p.origin ga ▸ gb)

/-- Among all square roots of the half-turn, centrality is
    equivalent to reversing the area of the ordered marks. -/
theorem rows_turn_basis_iff (law : ReturnsAt K e f o) (tr : Transport K D)
    (sq : SquaresTo K D (HalfTurn (Links K))) (da : D e a) (db : D f b)
    (neg : Plus (Links K) e f e t o) :
    CentralMotion K D ↔ Area (Links K) e f a b t := by
  obtain ⟨z,az⟩ := tr.1 a
  exact ⟨fun c => (rows_turn_central_square law c da db neg).mp sq,
    rows_turn_local_centre law tr da db az (rows_turn_square_chain law sq da az) neg⟩

#print axioms rows_turn_chain_skew
#print axioms rows_turn_skew
#print axioms rows_turn_columns
#print axioms rows_turn_local_centre
#print axioms rows_turn_basis_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsTurn
