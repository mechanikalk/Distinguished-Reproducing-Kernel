import ExtendDecide

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

open NativeIncidenceDiagram (IntegerTerm PointNear)

/- At a doubled denominator the squared radius halves. All the
   dilations below use marks in the same comparison geometry. -/
theorem double_mark (h : Basis.Basic Q e f i) (p : Spine Q e f o)
    (m : Mobile Q e f j) {n : Nat} (num : Numeral Q e f n.succ k)
    (pa : Positive Q e a) (ka : Times Q e f k a e) :
    ∃ l b, Numeral Q e f (n.succ+n).succ l ∧ Positive Q e b ∧
      Plus Q e f b b a ∧ Times Q e f l b e := by
  obtain ⟨l,nl,dbl⟩ := h.numeral_add num num
  obtain ⟨b,pb,half⟩ := pos_half m pa
  exact ⟨l,b,nl,pb,half,h.drawing_comm (norm_move_double p half dbl (h.drawing_comm ka))⟩

/- A finite Gaussian sample has rational squared norm. A bound by
   half the target radius supplies the strict rational remainder. -/
theorem strict_remainder (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
    (nx : NormGraph Q e f x z) (ratio : Origin Q z ∨ Positive Q e z)
    (bound : Bound Q e f x a) (pa : Positive Q e a) (dbl : Plus Q e f a a b) :
    ∃ g, Positive Q e g ∧ Plus Q e f z g b := by
  have pb := pos_add m pa pa dbl
  have l := m.panel.moves
  rcases ratio with zero|pz
  · exact ⟨_,pb,l.commute p.origin (l.plus_zero (pos_axis m pb) zero)⟩
  have strict := norm_strict_right p anc (norm_bound_le p anc nx bound) (norm_pos_step p anc m pa dbl)
  obtain ⟨g,add⟩ := l.solve p.origin (pos_axis m pz) (pos_axis m pb)
  rcases sr_pos_gap m pz pb add with zero|pg|⟨_,pos,neg⟩
  · exact False.elim (strict.2 ((norm_equal p add).mpr zero))
  · exact ⟨_,pg,add⟩
  obtain ⟨_,hz,op⟩ := (m.panel.opposite_iff _ _).mp neg
  have back := Direction.Gap.ungroup m.panel add op (l.plus_zero (pos_axis m pz) hz)
  have le : NormBelow Q e f b z := ⟨_,norm_represented p anc (pos_rep m pos),back⟩
  exact False.elim (strict.2 (norm_antisymm p ((norm_test p anc _ _).mp strict.1) le))

theorem near_zero (h : Basis.Basic Q e f i) (p : Spine Q e f o)
    (anc : Anchor Q e) (m : Mobile Q e f i) (pair : RatioPair Q e f i x)
    (bound : Bound Q e f x a) (pa : Positive Q e a) (dbl : Plus Q e f a a b)
    (inverse : Times Q e f k b e) : Flow.Near Q e x o k := by
  obtain ⟨z,nz,ratio⟩ := ratio_pair_norm m h.turning pair
  obtain ⟨g,pg,add⟩ := strict_remainder p anc m nz ratio bound pa dbl
  have pk := pos_inv m (pos_add m pa pa dbl) (h.drawing_comm inverse)
  obtain ⟨_,zk⟩ := p.product (norm_output nz) (pos_axis m pk)
  obtain ⟨_,gk⟩ := p.product (pos_axis m pg) (pos_axis m pk)
  have sum := p.right_dist add zk gk (h.drawing_comm inverse)
  have sub := m.panel.moves.commute p.origin (m.panel.moves.plus_zero (norm_input nz) p.origin)
  exact ⟨_,_,_,_,(m.panel.plus_iff _ _ _).mpr sub,(h.square_norm_iff _ _).mpr nz,
    (m.panel.times_iff _ _ _).mpr zk,pos_mul m pg pk gk,(m.panel.plus_iff _ _ _).mpr sum⟩

theorem quarter_step (m : Mobile Q e f i) (pa : Positive Q e a) (ab : Plus Q e f a a b)
    (bc : Plus Q e f b b c) (bx : Bound Q e f x a) (near : Ball Q e y x a) :
    Bound Q e f y c := by
  obtain ⟨_,add,bd⟩ := (ball_iff m (finite_axis ⟨_,pa,bx⟩) pa).mp near
  exact bound_sum m bx bd add ab bc

/- Two balls and one origin test give a squared norm bound of 16a. -/
theorem sixteen_step (m : Mobile Q e f i) (pa : Positive Q e a)
    (ab : Plus Q e f a a b) (bc : Plus Q e f b b c)
    (cr : Plus Q e f c c r) (rt : Plus Q e f r r t)
    (bx : Bound Q e f x a) (uv : Ball Q e u v a) (vx : Ball Q e v x a) :
    Bound Q e f u t := by
  have pb := pos_add m pa pa ab
  have big := radius_extend m (pos_rep m pb) bc (radius_extend m (pos_rep m pa) ab uv)
  exact quarter_step m (pos_add m pb pb bc) cr rt (quarter_step m pa ab bc bx vx) big

#print axioms double_mark
#print axioms strict_remainder
#print axioms near_zero
#print axioms quarter_step
#print axioms sixteen_step
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
