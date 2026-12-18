import RHNorm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f p n : X}

/-- A nonzero scalar has a unique positive magnitude and unit phase.
    Taking the norm of any square root of p gives the magnitude. -/
theorem normalize (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rp : Aligned Q e p) (np : ¬ SameRow Q p o) (pn : NormAt Q e o p n) :
    ∃ a c, ro_positive Q e o a ∧ am_mul Q e o a a n ∧ am_mul Q e o a c p ∧
      NormAt Q e o c e ∧ ∀ b d, ro_positive Q e o b → am_mul Q e o b d p →
        NormAt Q e o d e → b = a ∧ d = c := by
  obtain ⟨t,rt,tt⟩ := rr_root w rp
  obtain ⟨u,_,tu,_⟩ := am_star_total w rt
  obtain ⟨a,ta,_⟩ := am_total w rt u
  have mag : NormAt Q e o t a := ⟨u,tu,ta⟩
  have aa := norm_mul w mag mag tt pn
  have nn : ¬ SameRow Q n o := fun no => np ((norm_zero w pn).mp no)
  have pa : ro_positive Q e o a :=
    ⟨rr_norm w tu ta,fun ao => nn ((am_zero w aa).mpr (.inl ao))⟩
  have ra := ad_axis w aa
  obtain ⟨c,ca⟩ := ap_divide w ra rp pa.2
  have ac := aq_comm w ca ra
  have rc := ad_axis w ca
  obtain ⟨v,_,cv,_⟩ := am_star_total w rc
  obtain ⟨m,cm,_⟩ := am_total w rc v
  have nm := norm_mul w ⟨a,ro_self w pa.1,aa⟩ ⟨v,cv,cm⟩ ac pn
  have me := (am_cancel w nn nm (am_one_right w (ad_axis w nm))).mpr am_refl
  refine ⟨a,c,pa,aa,ac,⟨v,cv,am_move w cm am_refl am_refl me⟩,?_⟩
  intro b d pb bd de
  obtain ⟨s,bs,_⟩ := am_total w (ad_axis w bd) b
  have se := norm_mul w ⟨b,ro_self w pb.1,bs⟩ de bd pn
  have sn := am_congr w (am_one_right w (ad_axis w se)) se am_refl am_refl
  have ba := (rr_square_split w (am_move w bs am_refl am_refl sn) aa).resolve_right
    (fun h => pb.2 (ro_proper w pb.1 pa.1 h).1)
  exact ⟨pin (rw_exact pin ra) ba,pin (rw_exact pin rc)
    ((am_cancel w pa.2 (am_move w bd ba am_refl am_refl) ac).mpr am_refl)⟩

#print axioms normalize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
