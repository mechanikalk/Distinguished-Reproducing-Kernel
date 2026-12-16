import AxisRefine
import AxisSlack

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
variable {B : X → X → X} {k s d : X}

namespace RealAxis
open ExtensionTest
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

theorem refined_mono {n l : Nat} (h : n ≤ l) : refined n ≤ refined l := by
  have step {a b : Nat} (q : a ≤ b) : a.succ+a ≤ b.succ+b :=
    Nat.add_le_add (Nat.succ_le_succ q) q
  exact step (step (step (step (step h))))

theorem word_ratio (p : Spine Q e f o) (m : Mobile Q e f i)
    (pr : Printed Q e e U) (v : U k x) : Continuity.SignedRatio Q e x := by
  obtain ⟨_,_,_,_,out⟩ := pr
  obtain ⟨_,_,u⟩ := (out _ _).mp v
  exact scalar_signed p m _ u

/- An actual bound on a signed rational difference supplies
   the strict positive remainder required by the printed speed test. -/
theorem gap_speed (h : Basis.Basic Q e f i) (p : Spine Q e f o)
    (anc : Anchor Q e) (m : Mobile Q e f i)
    (rx : Continuity.SignedRatio Q e x) (ry : Continuity.SignedRatio Q e y)
    (pa : Positive Q e a) (dbl : Plus Q e f a a b) (inv : Times Q e f k b e)
    (v : Ball Q e x y a) : Flow.Near Q e x y k := by
  obtain ⟨d,sub,small⟩ := (ball_iff m (sr_axis m ry) pa).mp v
  have sd := scalar_gap m ry rx sub
  obtain ⟨n,sq⟩ := p.product (sr_axis m sd) (sr_axis m sd)
  have norm : NormGraph Q e f d n := ⟨_,sr_fixed m sd,sq⟩
  obtain ⟨_,pg,add⟩ := strict_remainder p anc m norm (sr_square m sd sq) small pa dbl
  have pk := pos_inv m (pos_add m pa pa dbl) (h.drawing_comm inv)
  obtain ⟨_,nk⟩ := p.product (norm_output norm) (pos_axis m pk)
  obtain ⟨_,gk⟩ := p.product (pos_axis m pg) (pos_axis m pk)
  have sum := p.right_dist add nk gk (h.drawing_comm inv)
  exact ⟨_,_,_,_,(m.panel.plus_iff _ _ _).mpr sub,(h.square_norm_iff _ _).mpr norm,
    (m.panel.times_iff _ _ _).mpr nk,pos_mul m pg pk gk,(m.panel.plus_iff _ _ _).mpr sum⟩

/- Compatibility makes all late centres close even though the input
   never supplied a witness common to any two balls. -/
theorem late_bound (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
    (loc : ∀ z, SquareValue Q e f z → Located Q e z) (good : Compatible Q e U)
    (mj : Mark Q e j) (rad : Radius Q e j a)
    (ab : Plus Q e f a a b) (bc : Plus Q e f b b c) (cd : Plus Q e f c c d)
    (mr : Mark Q e r) (ms : Mark Q e s) (jr : Later Q e j r) (js : Later Q e j s)
    (rx : Radial Q e x) (ry : Radial Q e y) (ux : U r x) (uy : U s y) :
    Ball Q e x y d := by
  obtain ⟨_,ra,_⟩ := radius_exists m mr
  obtain ⟨_,rb,_⟩ := radius_exists m ms
  have pa := radius_positive m mj rad
  have pb := pos_add m pa pa ab
  apply ball_slack p anc m loc rx ry (pos_add m pb pb bc) cd
  intro no
  apply good _ _ mr ms _ _ _ _ ux uy ra rb
  rintro ⟨_,xv,yv⟩
  exact no (ball_join m ry pa ab bc (radius_shrink m mj mr jr rad ra xv)
    (ball_reverse m pa (radius_shrink m mj ms js rad rb yv)))

#print axioms refined_mono
#print axioms word_ratio
#print axioms gap_speed
#print axioms late_bound
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
