import LabelRoots

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R M D P M' D' P' : X → X → Prop}
variable {K L K' L' : X → X → X → Prop} {e o f i p g : X}

/-- A nonempty finite set of scalar rows cannot admit translation by a
nonzero vector. The indices used here are the counts of the datum. -/
theorem label_translation (w : rw_marked Q e o f M D P) {k a c : X}
    (wa : LabelCoefficients Q e o k a) (rc : Aligned Q e c)
    (step : ∀ x, LabelCoefficients Q e o k x →
      ∃ y, IntrinsicSum Q x c y ∧ LabelCoefficients Q e o k y) :
    SameRow Q c o := by
  rcases ro_cases w c with co|nc
  · exact co
  let W := LabelCoefficients Q e o k
  let atRow := fun n y => ∃ t, am_mul Q e o c n t ∧ IntrinsicSum Q a t y
  have all : ∀ n, rc_count Q e o n → ∃ y, atRow n y ∧ W y := by
    intro n cn
    apply rc_induct cn (fun i => ∃ y, atRow i y ∧ W y)
    · intro i io
      obtain ⟨t,ct,_⟩ := am_total w rc i
      have to' := (am_zero w ct).mpr (.inr io)
      exact ⟨a,⟨t,ct,(rc_add_zero w to').mpr am_refl⟩,wa⟩
    rintro i j _ ⟨x,⟨t,ct,ax⟩,wx⟩ ij
    obtain ⟨y,xy,wy⟩ := step x wx
    obtain ⟨r,cr,_⟩ := am_total w rc j
    exact ⟨y,⟨r,cr,az_rotate w ax (ag_distrib w ij ct (am_one_right w rc) cr) xy⟩,wy⟩
  have inj : ∀ {i j x y}, atRow i x → atRow j y → SameRow Q x y → SameRow Q i j := by
    rintro i j x y ⟨t,it,ax⟩ ⟨r,jr,ay⟩ xy
    exact (am_cancel w nc it jr).mpr ((an_group w).cancel ax ay xy)
  let finite := fun B : X → Prop => ∀ i, rc_count Q e o i →
    (∀ j, rc_count Q e o j → ro_less Q e o i j → ∃ x, atRow j x ∧ B x) → False
  have single : ∀ x, finite (fun y => SameRow Q y x) := by
    intro x i ci tail'
    obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
    obtain ⟨l,jl⟩ := (an_group w).reversible.toProbeSum.total j e
    have cj := rc_succ ci ij
    obtain ⟨y,jy,yx⟩ := tail' j cj (roc_next w ij)
    obtain ⟨z,lz,zx⟩ := tail' l (rc_succ cj jl) (ro_trans w (roc_next w ij) (roc_next w jl))
    exact ro_strict w (roc_next w jl) (inj jy lz (am_trans yx (am_rev zx)))
  have more : ∀ x B, finite B → finite (fun y => SameRow Q y x ∨ B y) := by
    intro x B small i ci tail'
    have exclude : ∀ j y, rc_count Q e o j → ro_less Q e o i j →
        atRow j y → ¬ SameRow Q y x := by
      intro j y cj ij jy yx
      apply small j cj
      intro l cl jl
      obtain ⟨z,lz,zx|bz⟩ := tail' l cl (ro_trans w ij jl)
      · exact False.elim (ro_strict w jl (inj jy lz (am_trans yx (am_rev zx))))
      exact ⟨z,lz,bz⟩
    apply small i ci
    intro j cj ij
    obtain ⟨y,jy,h⟩ := tail' j cj ij
    exact ⟨y,jy,h.resolve_left (exclude j y cj ij jy)⟩
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,_,_,_,_,_,_,cover⟩ := label_roots w wa
  have small := more a₁ _ (more a₂ _ (more a₃ _ (more a₄ _ (more a₅ _ (single a₆)))))
  exfalso
  apply small o (rc_null am_refl)
  intro j cj _
  obtain ⟨y,jy,wy⟩ := all j cj
  exact ⟨y,jy,cover y wy⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
