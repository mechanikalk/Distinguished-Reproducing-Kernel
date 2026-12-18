import Response

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- Each axial square witnesses one overlap with D. In the presence
    of the weaker step test these overlaps propagate to every pair.
    No diagonal calibration or final return test is needed here. -/
theorem frame_local_return (sym : ∀ x y, Q x y → Q y x) (m : pmx_map Q M)
    (oe : M o e) (quiet : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (axis : wa_axis Q e o D) (step : ws_step Q e f M) :
    cpx_base Q e o M ∧ sgl_axis Q e o ∧
      ∀ x y u v, D x u → D y v → ent_same Q x y u v := by
  have shift : pmx_step Q e o M :=
    ⟨m,oe,fun x u xu => (step x u xu).elim Or.inr (fun branch => .inl branch.1)⟩
  obtain ⟨k,ke⟩ := (pmx_contact sym shift quiet).1
  have overlap := wa_backward (sym k e ke) d axis
  exact ⟨wt_stage sym m oe overlap quiet d fe step,wt_forget overlap,
    wt_restore sym m oe overlap quiet d fe step⟩

/-- Keep all five frame witnesses fixed. The axial square condition
    includes separation. One paired probe meeting the two diagonals
    calibrates the shift. The final universal return clause is separate. -/
theorem frame_local_iff (sym : ∀ x y, Q x y → Q y x) (m : pmx_map Q M)
    (oe : M o e) (quiet : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e) :
    (sgl_axis Q e o ∧ sgl_row Q e D ∧ sgl_step Q e f M) ↔
      wa_axis Q e o D ∧ ws_step Q e f M ∧ ws_positive Q e o M := by
  constructor
  · rintro ⟨axis,row,step⟩
    have fr : sgl_frame Q e o M := ⟨sym,m,oe,axis,f,D,quiet,d,fe,row,step⟩
    obtain ⟨base,recur⟩ := ent_marked.mp (sgl_exact.mp fr)
    exact ⟨wa_forward (wa_distinct fr) d (wt_required axis d row),
      ws_forget step,(ws_positive_iff base).mpr recur⟩
  rintro ⟨axis,step,probe⟩
  obtain ⟨base,ax,all⟩ := frame_local_return sym m oe quiet d fe axis step
  exact ⟨ax,all e,ls_step base ((ws_positive_iff base).mp probe) step⟩

#print axioms frame_local_return
#print axioms frame_local_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
