import AbcPatternLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n m : X}

/-- A relation supplies a target below m for every counting row below n.
    If agreement of targets forces agreement of sources, then n ≤ m.
    At a successor, reserve one image of the final source row and
    redirect any earlier use of the final target row to that image. -/
theorem abc_pigeon (w : rw_marked Q e o f M D P) {R : X → X → Prop}
    (hn : rc_count Q e o n) (hm : rc_count Q e o m)
    (all : ∀ x, rc_count Q e o x → Smaller Q e o x n →
      ∃ y, rc_count Q e o y ∧ Smaller Q e o y m ∧ R x y)
    (inj : ∀ x y a b, R x a → R y b → SameRow Q a b → SameRow Q x y) :
    Within Q e o n m := by
  refine rc_induct hn (fun i => ∀ j, rc_count Q e o j → ∀ T : X → X → Prop,
    (∀ x, rc_count Q e o x → Smaller Q e o x i →
      ∃ y, rc_count Q e o y ∧ Smaller Q e o y j ∧ T x y) →
    (∀ x y a b, T x a → T y b → SameRow Q a b → SameRow Q x y) →
    Within Q e o i j) ?_ ?_ m hm R all inj
  · intro i io j hj _ _ _
    exact ⟨j,hj,an_swap w ((rc_add_zero w io).mpr am_refl)⟩
  intro i k hi prev ik j hj T total unique
  obtain ⟨a,ha,aj,ia⟩ := total i hi ⟨e,count_one w,am_one_live w,ik⟩
  have nj : ¬ SameRow Q j o := fun jo =>
    read_no_back w aj ⟨a,ha,an_swap w ((rc_add_zero w jo).mpr am_refl)⟩
  obtain ⟨h,hh,hj'⟩ := (rc_cases hj).resolve_left nj
  let S := fun x b => (T x b ∧ ¬ SameRow Q b a) ∨
    (SameRow Q b a ∧ ∃ z, T x z ∧ SameRow Q z h)
  have supply : ∀ x, rc_count Q e o x → Smaller Q e o x i →
      ∃ y, rc_count Q e o y ∧ Smaller Q e o y h ∧ S x y := by
    intro x hx xi
    have xk : Smaller Q e o x k := by
      obtain ⟨g,hg,_,xg⟩ := xi
      obtain ⟨u,gu⟩ := (an_group w).reversible.toProbeSum.total g e
      exact ⟨u,rc_succ hg gu,roc_live w hg gu,az_rotate w xg gu ik⟩
    obtain ⟨y,hy,yj,xy⟩ := total x hx xk
    have ya : ¬ SameRow Q y a := fun same => read_no_back w xi
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (unique i x a y ia xy (am_rev same))⟩
    obtain ⟨g,hg,yg⟩ := abc_radix_previous w hj' yj
    rcases hs_row_cases w g o with go|ng
    · have yh := (rc_add_zero w go).mp yg
      obtain ⟨u,hu,au⟩ := abc_radix_previous w hj' aj
      have nu : ¬ SameRow Q u o := fun uo =>
        ya (am_trans yh (am_rev ((rc_add_zero w uo).mp au)))
      exact ⟨a,ha,⟨u,hu,nu,au⟩,.inr ⟨am_refl,y,xy,yh⟩⟩
    exact ⟨y,hy,⟨g,hg,ng,yg⟩,.inl ⟨xy,ya⟩⟩
  have separate : ∀ x y b c, S x b → S y c → SameRow Q b c → SameRow Q x y := by
    rintro x y b c (⟨xb,ba⟩|⟨ba,z,xz,zh⟩) (⟨yc,ca⟩|⟨ca,t,yt,th⟩) bc
    · exact unique x y b c xb yc bc
    · exact (ba (am_trans bc ca)).elim
    · exact (ca (am_trans (am_rev bc) ba)).elim
    exact unique x y z t xz yt (am_trans zh (am_rev th))
  obtain ⟨g,hg,ig⟩ := prev h hh S supply separate
  exact ⟨g,hg,an_swap w (az_rotate w (an_swap w ig) ik hj')⟩

#print axioms abc_pigeon
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
