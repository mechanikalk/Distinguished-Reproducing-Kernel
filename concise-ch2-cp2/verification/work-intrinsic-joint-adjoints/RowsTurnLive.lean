import RowsTurnLine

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

/-- A transport taking x to y and y to -x is skew at x. Only this
    fragment of the square law is used. -/
theorem rows_turn_local_skew (law : ReturnsAt K e f o) (tr : Transport K D)
    (xy : D x y) (yz : D y z) (xz : IntrinsicSum (Links K) x z o)
    (yx : Projective.pairing (Links K) e y x a) (xv : Projective.pairing (Links K) e x y b) :
    Plus (Links K) e f a b o := by
  have p := law.spine
  have probes := (law.source.transport_probes D).mp tr
  have zy := (probe_pair p (probes.2.2 yz xy) _).mp yx
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin yx.1 xv.1
  exact pair_unique p (add_first p (negate_reverse p xz) zy xv sum) (pair_zero_left p y) ▸ sum

/-- A live eigenrow gives a scalar of square minus one. Norm
    preservation and skewness are both derived at that row. -/
theorem rows_turn_live_phase (law : ReturnsAt K e f o) (tr : Transport K D)
    (nx : ¬ Origin (Links K) x) (xy : D x y) (yz : D y z)
    (xz : IntrinsicSum (Links K) x z o) (sc : ProjectiveScale (Links K) e i x y) :
    PhaseImage (Links K) e i := by
  obtain ⟨p,anc,_⟩ := geometry law
  have op := Seed.moves p.incidence p.moves
  have probes := (law.source.transport_probes D).mp tr
  obtain ⟨n,_,xx,_⟩ := pair_value p x x
  obtain ⟨b,_,xv,_⟩ := pair_value p x y
  obtain ⟨a,ia⟩ := p.product sc.1 xx.1
  obtain ⟨_,ib⟩ := p.product sc.1 xv.1
  have yy := (probe_pair p (probes.2.2 xy xy) _).mp xx
  obtain rfl := pair_unique p (scale_pairing_left p sc xv ib) yy
  have skew := rows_turn_local_skew law tr xy yz xz (scale_pairing_left p sc xx ia) xv
  obtain ⟨_,ii⟩ := p.product sc.1 sc.1
  obtain ⟨_,ia'⟩ := p.product sc.1 (product_axis ia)
  have neg := p.left_dist skew ia' ib (p.times_zero_right sc.1)
  obtain ⟨_,add⟩ := op.sum_exists p.origin (.inl rfl) (product_axis ii)
  obtain ⟨_,prod⟩ := p.product add.1 xx.1
  obtain rfl := op.single p.origin
    (p.right_dist add (p.unit_left xx.1) (p.associate ii ia ia') prod) (op.commute p.origin neg)
  obtain rfl := p.cancel_right ((diagonal_live p xx).mp nx) prod (p.times_zero_left xx.1)
  obtain ⟨_,adj⟩ := adjoint_exists p sc.1
  exact (phase_image_iff p anc).mpr ⟨_,adj,Cycle.root law adj ((Cycle.edge_square p anc adj ii).mpr add)⟩

/-- A square specified modulo incidence rows still gives an exact
    intrinsic negative on every two-step chain. -/
theorem rows_turn_square_chain (law : ReturnsAt K e f o)
    (sq : SquaresTo K D (HalfTurn (Links K))) (xy : D x y) (yz : D y z) :
    IntrinsicSum (Links K) x z o := by
  have p := law.spine
  obtain ⟨w,xw⟩ := (halfturn_bridge p).left x
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gz⟩ := p.cover z
  obtain ⟨_,_,gw⟩ := p.cover w
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gz gw (sq xy yz xw)
  obtain ⟨l,r⟩ := negate_coords p gx gw ((half_iff p x w).mp xw)
  exact (p.incidence.intrinsic_sum p.moves _ _ _).mp
    ⟨_,_,_,_,_,_,gx,gz,l,r,p.row_zero (zero_axis p.origin)⟩

/-- Reversal of the signed area on one live consecutive pair suffices.
    It gives a phase on that very row and global central square roots. -/
theorem rows_turn_one_pair (law : ReturnsAt K e f o) (tr : Transport K D)
    (sq : SquaresTo K D (HalfTurn (Links K))) (nx : ¬ Origin (Links K) x)
    (xy : D x y) (yz : D y z)
    (ar : Area (Links K) e f x y t) (br : Area (Links K) e f y z w)
    (neg : Plus (Links K) e f t w o) :
    (∃ i, ProjectiveScale (Links K) e i x y ∧ PhaseImage (Links K) e i) ∧ CentreRoots K := by
  obtain ⟨p,_,ab,_⟩ := geometry law
  have xz := rows_turn_square_chain law sq xy yz
  obtain ⟨i,sc⟩ := rows_turn_reverse_line p ab nx xz ar br neg
  have ph := rows_turn_live_phase law tr nx xy yz xz sc
  exact ⟨⟨i,sc,ph⟩,(Cycle.roots law).mp ⟨i,(Cycle.phase_iff law).mpr ph⟩⟩

#print axioms rows_turn_local_skew
#print axioms rows_turn_live_phase
#print axioms rows_turn_square_chain
#print axioms rows_turn_one_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsTurn
