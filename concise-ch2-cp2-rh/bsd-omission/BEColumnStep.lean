import BEColumnKeep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B h g a b c d i j k l m n p q r s t u v x y z N Z : X}

/-- Separate the full prime power, allowing exponent zero when the
    input itself is the cofactor. The unscaled column then starts at one. -/
theorem be_column_start (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h)) (hp : CountPrime Q e o p)
    (keep : ¬ CountDvd Q e o p h) (hb : rc_count Q e o b)
    (fz : BUCoeff Q e o A B h b z) :
    ∃ N Z k d c u i v, BUCount Q e o A B p N ∧ IntrinsicSum Q N Z o ∧
      rpow_at Q e o p k d ∧ BQRepeat Q e o p Z k u i ∧
      rc_count Q e o c ∧ ¬ CountDvd Q e o p c ∧ am_mul Q e o d c b ∧
      BUCoeff Q e o A B h c v ∧ am_mul Q e o u v z := by
  rcases cd_decide w hp.1 hb with pb|miss
  · obtain ⟨k,d,c,u,v,⟨_,_,pow,hc,pc,dc⟩,loc,prev,uv⟩ := bu_strip w law fz hp pb
    obtain ⟨_,N,Z,i,read,NZ,walk⟩ := loc.resolve_left (fun hit => keep hit.1)
    exact ⟨N,Z,k,d,c,u,i,v,read,NZ,pow,walk,hc,pc,dc,prev,uv⟩
  obtain ⟨_,loc⟩ := (law p o hp (rc_null am_refl)).1
  obtain ⟨_,N,Z,_,read,NZ,_⟩ := loc.resolve_left (fun hit => keep hit.1)
  exact ⟨N,Z,o,e,b,e,e,z,read,NZ,rpow_zero (cd_axis w hp.1),
    fun _ start _ => start o am_refl,hb,miss,am_one_left,fz,am_one_left⟩

/-- Advance a power and a column together. Uniqueness of the full
    product identifies the new coefficient even if the cofactor reads zero. -/
theorem be_column_next (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h)) (hp : CountPrime Q e o p)
    (keep : ¬ CountDvd Q e o p h) (read : BUCount Q e o A B p N)
    (NZ : IntrinsicSum Q N Z o) (hZ : Whole Q e o Z)
    (pow : rpow_at Q e o p k d) (walk : BQRepeat Q e o p Z k u i)
    (hc : rc_count Q e o c) (pc : ¬ CountDvd Q e o p c)
    (dc : am_mul Q e o d c b) (prev : BUCoeff Q e o A B h c v)
    (pb : am_mul Q e o p b m) (fy : BUCoeff Q e o A B h m y) :
    ∃ l r t j, rpow_at Q e o p l r ∧ BQRepeat Q e o p Z l t j ∧
      NormStep Q e o Z p u i t j ∧ am_mul Q e o r c m ∧ am_mul Q e o t v y := by
  have rp := cd_axis w hp.1
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨r,pd,_⟩ := am_total w rp d
  have pr := rpow_succ pow kl pd
  have rc := am_compose w pd dc pb
  obtain ⟨t,j,step⟩ := norm_step_total w (am_star_axis w (whole_real w hZ)) rp u i
  have run : BQRepeat Q e o p Z l t j :=
    fun S start next => next k l u i t j (walk S start next) kl step
  obtain ⟨s,tv,_⟩ := am_total w (am_star_axis w (whole_real w (bu_signed w hp.1 hZ run).1)) v
  have fs : BUCoeff Q e o A B h m s :=
    bu_push ⟨hp,roc_live w (rpow_count pow) kl,pr,hc,pc,rc⟩
      (.inr ⟨keep,N,Z,j,read,NZ,run⟩) prev tv
  exact ⟨l,r,t,j,pr,run,step,rc,am_move w tv am_refl am_refl (bu_unique w law fs fy)⟩

#print axioms be_column_start
#print axioms be_column_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
