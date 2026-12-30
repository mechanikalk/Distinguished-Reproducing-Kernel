import RHSelfMotion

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- On a nonblank transverse line the two readings can be distinguished
    in both directions. This requires no crossing witness or separation. -/
theorem self_distinguish (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (ft : Contact.A Q f t) (live : ¬ Origin Q t) :
    ¬ CalAxis (Contact.Agree Q) e t := by
  obtain ⟨_,_,p,h⟩ := (short_move sym loop whole rot fe ft).resolve_left live
  have et : Contact.Agree Q e t o := by
    have quiet := oc_quiet sym p h (show sx_quiet Q e f from
      fun a ea => hs_perp_line rot fe (rw_align ea))
    exact (frame_directional sym).mpr fun a ea =>
      ⟨fun q => (quiet a ea q).elim,fun q => (zero a q).elim⟩
  have te : Contact.Agree Q t e o := by
    intro u tu
    have fu := (p.1.2.2 h u).mpr (total_aligned_flip (frame_direction.mp tu))
    exact ⟨fun q => (rot.2 f e fe u fu (sym _ _ q)).elim,fun q => (zero u q).elim⟩
  rintro (full|inc)
  · exact zero e ((full e o te e e (.inl (fun _ => Iff.rfl))).mp loop)
  have row := (point t o).mpr ⟨.inr (fun ⟨a,_,oa⟩ => zero a oa),
    fun a ta => (inc t o et a ta).symm⟩
  exact live (fun a ta => zero a ((row a).mpr ta))

/-- If a failed reconstruction of (4) has an actual common test,
    every transverse crossing needed for the construction follows. -/
theorem self_cross (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (witness : ∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) :
    ∀ t, Contact.A Q f t → ¬ Origin Q t → ∃ d, Q d e ∧ Q d t := by
  intro t ft live
  obtain ⟨d,ed,td⟩ := witness e t (self_distinguish sym loop whole rot fe zero point ft live)
  exact ⟨d,sym _ _ ed,sym _ _ td⟩

/-- A geometry with an actual solution answers (4) positively on
    either side. The negative branch alone would not produce a test. -/
theorem self_dichotomy (w : rw_marked Q e o f M D P) (x y : X) :
    Contact.A Q x y ∨ ∃ t, Q x t ∧ Q y t := by
  obtain ⟨k,nk,same⟩ := rsl_join w x y
  rcases rsl_test w nk x with ⟨t,kt,xt⟩|miss
  · exact .inr ⟨t,xt,(same t kt).mp xt⟩
  have other : sx_quiet Q k y := fun t kt yt => miss t kt ((same t kt).mpr yt)
  rcases ag_classify w x with z|⟨u,h⟩
  · exact .inl (.inr fun ⟨t,xt,_⟩ => z t xt)
  exact .inl (frame_direction.mpr (af_shorten w (fun b => b u h) nk miss other))

/-- Recover the direction itself and, outside it, a test demonstrating
    the failure of membership. -/
theorem self_witness (w : rw_marked Q e o f M D P) :
    (∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) ∧
    (∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) := by
  exact ⟨fun _ _ => (calibration_axis w).symm,fun k x no =>
    (self_dichotomy w k x).resolve_left (fun h => no ((calibration_axis w).mpr h))⟩

#print axioms self_distinguish
#print axioms self_cross
#print axioms self_dichotomy
#print axioms self_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
