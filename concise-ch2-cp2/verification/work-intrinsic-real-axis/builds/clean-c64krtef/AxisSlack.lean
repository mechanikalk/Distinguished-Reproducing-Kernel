import ExtendEntry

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


/- Locating the squared distance between two thresholds turns a
   double-negated small ball into a witnessed larger one. -/
theorem ball_slack (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
    (loc : ∀ z, SquareValue Q e f z → Located Q e z)
    (rx : Radial Q e x) (ry : Radial Q e y) (pa : Positive Q e a)
    (ab : Plus Q e f a a b) (near : ¬ ¬ Ball Q e x y a) : Ball Q e x y b := by
  obtain ⟨d,add⟩ := m.panel.moves.solve p.origin ry rx
  obtain ⟨n,norm⟩ := Basis.norm_axis m.panel ((m.panel.plus_iff _ _ _).mpr add).2.1
  rcases loc n (norm_represented p anc ⟨d,norm⟩) a a b pa pa
      ((m.panel.plus_iff _ _ _).mpr ab) with large|small
  · apply False.elim
    apply near
    intro close
    exact large.2 (norm_antisymm p ((norm_test p anc _ _).mp large.1)
      (norm_bound_le p anc norm (ball_to m pa add close)))
  exact ball_from m add (bound_of_norm_le p anc norm ((norm_test p anc _ _).mp small.1))

/- Two displacements of squared size at most a have sum of squared
   size at most 4a. The bound is taken on the original marked ray. -/
theorem ball_join (m : Mobile Q e f i) (rz : Radial Q e z) (pa : Positive Q e a)
    (ab : Plus Q e f a a b) (bc : Plus Q e f b b c)
    (u : Ball Q e x y a) (v : Ball Q e y z a) : Ball Q e x z c := by
  obtain ⟨_,zy,t⟩ := (ball_iff m rz pa).mp v
  obtain ⟨_,yx,w⟩ := (ball_iff m zy.1 pa).mp u
  obtain ⟨_,ho⟩ := m.tests.origin
  obtain ⟨hb,l,r,s⟩ := m.panel.toPanel
  obtain ⟨_,sum⟩ := l.sum_exists ho ((m.panel.plus_iff _ _ _).mpr zy).2.1
    ((m.panel.plus_iff _ _ _).mpr yx).2.1
  exact ball_from m (l.regroup r s hb zy sum yx) (bound_sum m t w sum ab bc)

/- For k=j+n the radius at j exceeds that at k by n times the
   product of the two radii. The difference is a represented norm. -/
theorem radius_shrink (m : Mobile Q e f i) (mj : Mark Q e j) (mk : Mark Q e k)
    (jk : Later Q e j k) (ra : Radius Q e j a) (rb : Radius Q e k b)
    (d : Ball Q e x y b) : Ball Q e x y a := by
  have p := m.panel
  obtain ⟨hb,l,r,s⟩ := p.toPanel
  have pa := radius_positive m mj ra
  have pb := radius_positive m mk rb
  obtain ⟨_,ja,ia⟩ := ra
  obtain ⟨_,kb,ib⟩ := rb
  obtain ⟨n,mn,jn⟩ := jk
  have next := Direction.Gap.swap p ((p.plus_iff _ _ _).mp jn)
    ((p.plus_iff _ _ _).mp ja) ((p.plus_iff _ _ _).mp kb)
  obtain ⟨_,jb⟩ := l.product_exists r s (mj.step ja).radial (pos_axis m pb)
  obtain ⟨_,nb⟩ := l.product_exists r s mn.radial (pos_axis m pb)
  have total := l.left_dist r s hb next (p.drawing_comm jb) (p.drawing_comm nb)
    (p.drawing_comm ((p.inverse_iff _ _).mp ib))
  obtain ⟨_,ajb⟩ := l.product_exists r s (pos_axis m pa) (product_axis jb)
  obtain ⟨_,anb⟩ := l.product_exists r s (pos_axis m pa) (product_axis nb)
  have same := l.undo r s hb (p.drawing_comm ((p.inverse_iff _ _).mp ia)) jb ajb
  have gap := l.left_dist r s hb total (same.symm ▸ ajb) anb (l.times_one r (pos_axis m pa))
  exact radius_extend m (norm_prod p (pos_rep m pa) (norm_prod p (pos_mark_rep m mn)
    (pos_rep m pb) nb) anb) gap d

#print axioms ball_slack
#print axioms ball_join
#print axioms radius_shrink
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
