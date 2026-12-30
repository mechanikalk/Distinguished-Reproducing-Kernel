import OPShiftMiss

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Write the displacement as b*l. Since b² divides the displacement,
    b divides l. Hence every prime of the displacement divides l and
    misses the new cofactor 1+l*(a+x). -/
theorem op_shift_fixed_term (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (aa : am_mul Q e o a a s) (ae : IntrinsicSum Q s e b)
    (ng : ¬ SameRow Q g o) (bb : am_mul Q e o b b t) (tg : CountDvd Q e o t g)
    (hp : CountPrime Q e o p) (ph : CountDvd Q e o p h) (gh : CountDvd Q e o g h)
    (ah : IntrinsicSum Q a h x) (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n) :
    OPPrimePart Q e o p n g := by
  have hb := rc_succ (count_mul w ha ha aa) ae
  have bg : CountDvd Q e o b g := cd_trans w ⟨b,hb,bb⟩ tg
  have nb : ¬ SameRow Q b o := by
    obtain ⟨u,_,bu⟩ := bg
    exact fun bo => ng ((am_zero w bu).mpr (.inl bo))
  obtain ⟨l,hl,bl⟩ := cd_trans w bg gh
  have dl := op_unscale w nb hb bb bl (cd_trans w tg gh)
  have pl : CountDvd Q e o p l := (count_euclid w hp hb hl bl ph).elim
    (fun pb => cd_trans w pb dl) (fun hit => hit)
  obtain ⟨u,ax⟩ := (an_group w).reversible.toProbeSum.total a x
  have hx := count_add w ha (count_mul w hb hl bl) ah
  obtain ⟨v,hv,lu⟩ := cd_mul w hl (count_add w ha hx ax)
  obtain ⟨z,ve⟩ := (an_group w).reversible.toProbeSum.total v e
  have bz := op_shift_factor w ha aa ae hl bl ah xx ce ax lu ve
  have ze := (op_shift_residues w ha aa ae hl bl ah xx ce ax lu ve hp.1 hp.2.1 pl).2.2.1
  have miss : ¬ CountDvd Q e o p z := by
    intro pz
    obtain ⟨i,hi,pi⟩ := residue_dvd_transport w hp.1 ze pz
    exact hp.2.2.1 (factor_one w hp.1 hi pi).1
  have hz := rc_succ hv ve
  intro i y pow yn
  exact cd_trans w (op_power_cancel w hp pow hz hb miss (aq_comm w bz (cd_axis w hz)) yn) bg

#print axioms op_shift_fixed_term
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
