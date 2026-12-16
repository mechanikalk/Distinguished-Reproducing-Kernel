import SignedMotionSections

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}
variable {sign : Bool} {a' b' c' d' i' j' k' l' u' v' x' y' z' : X}

/-- Compare the contacts of an output against the moved test points
    with those of the transformed input against the transformed tests. -/
def hs_motion_read (Q R S : X → X → Prop) (a b : X) :=
  ∀ k u v t r, S a u → S k v → R k t → R v r → (Q b t ↔ Q u r)

theorem hs_motion_read_iff (w : rw_marked Q e o f M D P) (h : hs_perp_motion Q R) :
    hs_motion_read Q R (hs_chart_action Q e o sign x y) a b ↔
      rf_reproduce Q (hs_chart_action Q e o sign x y) a b := by
  obtain ⟨S,s,live,col,_⟩ := hs_motion_sections w h
  apply Iff.trans _ (hs_chart_one w s live)
  constructor
  · intro g k u v au kv
    obtain ⟨t,kt⟩ := h.1.left k
    obtain ⟨r,vr⟩ := h.1.left v
    exact (col kt b).trans ((g k u v t r au kv kt vr).trans (col vr u).symm)
  intro g k u v t r au kv kt vr
  exact (col kt b).symm.trans ((g k u v au kv).trans (col vr u))

theorem hs_motion_compact (w : rw_marked Q e o f M D P) (h : hs_perp_motion Q R) :
    hs_motion_read Q R (hs_chart_action Q e o true x y) e z ↔ ac_compact Q e o x y z :=
  (hs_motion_read_iff w h).trans (hs_chart_compact w)

theorem hs_motion_partner (w : rw_marked Q e o f M D P) (h : hs_perp_motion Q R) :
    ((Origin Q z ∧ hs_motion_read Q R (hs_chart_action Q e o false x y) e z) ∨
      hs_motion_read Q R (hs_chart_action Q e o false x y) z e) ↔ ac_partner Q e o x y z := by
  apply Iff.trans _ (hs_chart_partner w)
  constructor
  · rintro (⟨oz,p⟩|p)
    · exact .inl ⟨oz,(hs_motion_read_iff w h).mp p⟩
    exact .inr ((hs_motion_read_iff w h).mp p)
  rintro (⟨oz,p⟩|p)
  · exact .inl ⟨oz,(hs_motion_read_iff w h).mpr p⟩
  exact .inr ((hs_motion_read_iff w h).mpr p)

/-- No particular symmetry is required in the input. A single one
    suffices for the two tables, and all choices give the same outputs. -/
theorem hs_motion_return :
    rax_solution Q e K L ↔ ∃ o f M D P, rw_marked Q e o f M D P ∧
      ∀ R, hs_perp_motion Q R →
        (∀ x y z, K x y z ↔ hs_motion_read Q R (hs_chart_action Q e o true x y) e z) ∧
        (∀ x y z, L x y z ↔
          (Origin Q z ∧ hs_motion_read Q R (hs_chart_action Q e o false x y) e z) ∨
            hs_motion_read Q R (hs_chart_action Q e o false x y) z e) := by
  apply (rax_solution_iff.trans au_criterion).trans
  constructor
  · rintro ⟨o,f,M,D,P,w,k,l⟩
    exact ⟨o,f,M,D,P,w,fun _ h =>
      ⟨fun x y z => (k x y z).trans (hs_motion_compact w h).symm,
        fun x y z => (l x y z).trans (hs_motion_partner w h).symm⟩⟩
  rintro ⟨o,f,M,D,P,w,read⟩
  obtain ⟨R,h,_⟩ := hs_perp_exists w
  obtain ⟨k,l⟩ := read R h
  exact ⟨o,f,M,D,P,w,fun x y z => (k x y z).trans (hs_motion_compact w h),
    fun x y z => (l x y z).trans (hs_motion_partner w h)⟩

#print axioms hs_motion_read
#print axioms hs_motion_read_iff
#print axioms hs_motion_compact
#print axioms hs_motion_partner
#print axioms hs_motion_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
