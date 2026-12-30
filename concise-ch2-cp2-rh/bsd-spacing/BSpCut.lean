import BBReturn
import BSpDiff

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F : X → X → Prop}
variable {e o f p d n x y : X}

/-- Set the readings at multiples of p to zero. -/
def BSpCut (Q : X → X → Prop) (e o p : X) (F : X → X → Prop) (n x : X) : Prop :=
  (CountDvd Q e o p n ∧ SameRow Q x o) ∨ (¬ CountDvd Q e o p n ∧ F n x)

theorem bsp_cut_data (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hp : CountPrime Q e o p) :
    BOData Q e o (BSpCut Q e o p F) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi ni
    rcases cd_decide w hp.1 hi with yes|no
    · exact ⟨o,.inl ⟨yes,am_refl⟩⟩
    obtain ⟨v,iv⟩ := data.1 i hi ni
    exact ⟨v,.inr ⟨no,iv⟩⟩
  · rintro i v hi ni (⟨_,vo⟩|⟨_,iv⟩)
    · exact .inl (rc_null vo)
    exact data.2.1 i v hi ni iv
  rintro i j u v hi ni ij (⟨pi',uo⟩|⟨no,iu⟩) (⟨pj,vo⟩|⟨miss,jv⟩)
  · exact am_trans uo (am_rev vo)
  · exact (miss (cd_move w pi' am_refl ij)).elim
  · exact (no (cd_move w pj am_refl (am_rev ij))).elim
  exact data.2.2 i j u v hi ni ij iu jv

/-- Compare both divisor columns through n = p d. Every spacing new
    at n is divisible by p and contributes zero after the cut. -/
theorem bsp_cut_same (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hp : CountPrime Q e o p)
    (hd : rc_count Q e o d) (pd : am_mul Q e o p d n) (nn : ¬ SameRow Q n o)
    (left : BODiv Q e o (BSpCut Q e o p F) d y)
    (right : BODiv Q e o (BSpCut Q e o p F) n x) : SameRow Q y x := by
  have hn := count_mul w hp.1 hd pd
  have nd := fun z => nn ((am_zero w pd).mpr (.inr z))
  have dn : CountDvd Q e o d n := ⟨p,hp.1,aq_comm w pd (cd_axis w hd)⟩
  have cut := bsp_cut_data w data hp
  have first := bl_cols w (ba_ones w) cut hd nd
  have last := bl_cols w (ba_ones w) cut hn nn
  obtain ⟨a,old⟩ := bo_exists w first (rc_null am_refl) hn
  obtain ⟨b,all⟩ := bo_exists w last (rc_null am_refl) hn
  have ay := ba_fold_column w cut hd nd (divisor_within w hd nn dn) old left
  have bx := ba_fold_column w cut hn nn (bo_inside w) all right
  refine am_trans (am_rev ay) (am_trans (bo_forward w last ?_ old all) bx)
  intro i u v hi ni iu iv
  have l := bb_pass_value w cut hi ni iu
  have r := bb_pass_value w cut hi ni iv
  rcases cd_decide w hi hd with hit|miss
  · obtain ⟨z,iz⟩ := cut.1 i hi ni
    exact am_trans (l.1 hit z iz) (am_rev (r.1 (cd_trans w hit dn) z iz))
  refine am_trans (l.2 miss) (am_rev ?_)
  rcases cd_decide w hi hn with yes|no
  · have pi' := bb_pass_cover w hp (rpow_one w (cd_axis w hp.1)) pd nn ⟨d,hd,pd⟩ hi ni yes miss
    exact r.1 yes o (.inl ⟨pi',am_refl⟩)
  exact r.2 no

theorem bsp_cut_div (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hp : CountPrime Q e o p) :
    BSpDiff Q e o p (BODiv Q e o (BSpCut Q e o p F)) (BSpCut Q e o p (BODiv Q e o F)) := by
  rintro i u v t hi ni read (⟨a,ha,pa,prev⟩|⟨no,vo⟩) out
  · have blank := (out.resolve_right (fun miss => miss.1 ⟨a,ha,pa⟩)).2
    exact an_swap w ((rc_add_zero w blank).mpr (bsp_cut_same w data hp ha pa ni prev read))
  have full := (out.resolve_left (fun yes => no yes.1)).2
  refine (rc_add_zero w vo).mpr ((bo_repeat_data w (bsp_cut_data w data hp)).2.2
    i i t u hi ni am_refl ?_ read)
  refine full (fun j s => BOScan Q e o (BSpCut Q e o p F) i j s) (fun _ _ => bo_start) ?_
  rintro a b r s ha old ab (⟨hit,z,bz,rz⟩|miss)
  · exact bo_next ha old ab (.inl ⟨hit,z,.inr ⟨fun pb => no (cd_trans w pb hit),bz⟩,rz⟩)
  exact bo_next ha old ab (.inr miss)

#print axioms BSpCut
#print axioms bsp_cut_data
#print axioms bsp_cut_same
#print axioms bsp_cut_div
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
