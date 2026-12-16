import ReturnForcedMerge

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {P R U V A B C T W : X → X → Prop}


/-- Read off the two components using a perpendicular frame. Names
    for the sum need only coincide up to incidence. -/
theorem fj_components (g : fj_base Q e o M) (ra : Radial Q e a)
    (na : ¬ Origin Q a) (ni : ¬ Origin Q i) (ei : sx_quiet Q e i) (ai : sx_quiet Q a i)
    (x : X) : ∃ b d r, Aligned Q a b ∧ Aligned Q i d ∧ IntrinsicSum Q b d r ∧ SameRow Q x r := by
  have ne := ex_live_e g.1 g.2.1
  have move := fj_four_change g ne na (show Aligned Q e a from ⟨_,ra,fun _ => Iff.rfl⟩)
  have cross := fj_four_cross g ni ei
  obtain ⟨b,xb,bo⟩ := cross x o
  obtain ⟨d,od,dx⟩ := cross o x
  have p := (fj_addition g).reversible
  obtain ⟨r,sum⟩ := p.total b d
  have z := (fj_origin g).1
  have same := fj_four_separate g ne ni (fj_away g ni ei) (p.compatible ne xb od (p.zero z x).2 sum)
    (p.compatible ni (flip bo) (flip dx) (p.zero z x).1 sum)
  exact ⟨b,d,r,(fj_ray g na ni (fj_reverse g ni ai) b).mpr (flip bo),
    (fj_ray g ni na ai d).mpr ((move o d).mpr od),sum,same⟩

/-- The same scalar displacement on the two rays, including zero. -/
def fj_match (Q : X → X → Prop) (o a i b c : X) :=
  (b=o ∧ c=o) ∨ ∃ U V, sc_pair Q U V ∧ U a b ∧ U i c

theorem fj_partner (g : fj_base Q e o M) (na : ¬ Origin Q a)
    (ab : Aligned Q a b) (i : X) : ∃ c, fj_match Q o a i b c := by
  rcases (fj_classify g b).2 with eq|⟨t,bt⟩
  · exact ⟨o,.inl ⟨eq,rfl⟩⟩
  obtain ⟨_,_,p,h⟩ := fj_access g na (fun z => z t bt) ab
  obtain ⟨c,ic⟩ := p.1.1 i
  exact ⟨c,.inr ⟨_,_,p,h,ic⟩⟩

theorem fj_scale_second (g : fj_base Q e o M) (h : fj_sense Q x a u i)
    (p : fj_match Q o a i b c) : fj_sense Q x b u c := by
  intro P R s t r bs ct
  rcases p with ⟨rfl,rfl⟩|⟨U,V,d,ab,ic⟩
  · exact fj_both_zero g.1 (fj_origin g).1 (fj_origin g).1 _ _ r bs ct
  exact h (sc_join d r) ⟨_,ab,bs⟩ ⟨_,ic,ct⟩

theorem fj_scale_first (g : fj_base Q e o M) (h : fj_sense Q a x i u)
    (p : fj_match Q o a i b c) : fj_sense Q b x c u := by
  intro _ _ _ _ q r s
  exact fj_transpose g.1 (fj_scale_second g (fj_transpose g.1 h) p) q r s

theorem fj_sum_second (g : fj_base Q e o M) (h : fj_sense Q y x v u)
    (h' : fj_sense Q y b v d) (s : IntrinsicSum Q x b c) (t : IntrinsicSum Q u d a) :
    fj_sense Q y c v a := by
  intro _ _ _ _ q r p
  exact fj_transpose g.1 (fj_merge g (fj_transpose g.1 h) (fj_transpose g.1 h') s t) q r p

#print axioms fj_components
#print axioms fj_match
#print axioms fj_partner
#print axioms fj_scale_second
#print axioms fj_scale_first
#print axioms fj_sum_second
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
