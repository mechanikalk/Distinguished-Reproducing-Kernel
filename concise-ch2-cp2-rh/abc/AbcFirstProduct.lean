import AbcMirrorProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k Y : X}

/-- Multiply only at selected heights through Y. Each factor costs
    at most Y and adds a fresh height to the listing. The empty
    listing starts at the zeroth power of Y. -/
theorem abc_selected_product (w : rw_marked Q e o f M D P)
    (T : X → Prop) (live : ∀ c, T c → ¬ SameRow Q c o)
    (test : ∀ c, rc_count Q e o c → T c ∨ ¬ T c)
    (move : ∀ c d, rc_count Q e o c → rc_count Q e o d → SameRow Q c d → T c → T d)
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o) :
    ∃ j u p, rc_count Q e o j ∧ rc_count Q e o u ∧ (¬ SameRow Q u o) ∧
      rpow_at Q e o Y j p ∧ Within Q e o u p ∧
      (∀ c, rc_count Q e o c → Within Q e o c Y → T c →
        CountDvd Q e o c u) ∧
      ∃ R : X → X → Prop,
        (∀ i, rc_count Q e o i → Smaller Q e o i j →
          ∃ c, R i c ∧ Within Q e o c Y ∧ T c) ∧
        ∀ i l c d, R i c → R l d → SameRow Q c d → SameRow Q i l := by
  obtain ⟨j,u,p,hj,hu,nu,Yp,up,all,listing⟩ :=
    abc_mirror_product w T (SameRow Q) live test move
      (fun _ _ _ cd cv => am_trans (am_rev cd) cv) hY hY nY
      (fun c hc cY pick => ⟨c,hc,live c pick,cY,am_refl⟩)
  refine ⟨j,u,p,hj,hu,nu,Yp,up,?_,listing⟩
  intro c hc cY pick
  obtain ⟨v,cv,vu⟩ := all c hc cY pick
  exact cd_move w vu (am_rev cv) am_refl

theorem abc_first_product (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o) :
    ∃ j u p, rc_count Q e o j ∧ rc_count Q e o u ∧ (¬ SameRow Q u o) ∧
      rpow_at Q e o Y j p ∧ Within Q e o u p ∧
      (∀ c, rc_count Q e o c → Within Q e o c Y → AbcEarlyHeight Q e o k c →
        CountDvd Q e o c u) ∧
      ∃ R : X → X → Prop,
        (∀ i, rc_count Q e o i → Smaller Q e o i j →
          ∃ c, R i c ∧ Within Q e o c Y ∧ AbcEarlyHeight Q e o k c) ∧
        ∀ i l c d, R i c → R l d → SameRow Q c d → SameRow Q i l := by
  refine abc_selected_product w (AbcEarlyHeight Q e o k) ?_ (fun _ => abc_quiet_decide w hk)
    (fun _ _ => abc_quiet_move w) hY nY
  rintro c ⟨a,b,_,_,_,_,_,ha,hb,na,_,sum,_⟩
  exact abc_add_live w ha hb na sum

#print axioms abc_selected_product
#print axioms abc_first_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
