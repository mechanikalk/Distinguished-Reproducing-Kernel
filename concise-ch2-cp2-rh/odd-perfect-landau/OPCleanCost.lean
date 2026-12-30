import OPCleanThin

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

/-- Assign labels in the enlarged band while retaining the
    original marks. Each prime power above the block width
    meets at most two marks per label. -/
theorem op_clean_cost_power {F B C : X} {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F)
    (nf : ¬ SameRow Q F o) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (pc : CountPrime Q e o c) (pow : rpow_at Q e o c h C) (cp : CountDvd Q e o c C)
    (mc : Smaller Q e o m C) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hB : rc_count Q e o B) (mb : am_mul Q e o m B g)
    (kg : Within Q e o k g) (db : am_mul Q e o d B j)
    (prod : OPRowProduct Q e o S i y)
    (all : ∀ p, S p → ∃ q, rc_count Q e o q ∧ OPNestHit Q e o F k v p q ∧ CountDvd Q e o C q) :
    Within Q e o i j := by
  refine op_sift_cost_band (T := fun p l => S p ∧ OPManyBlock Q e o F k v m p l)
    w two hB db prod ?_ ?_ ?_
  · rintro p a b ⟨sp,hp,vp,x,z,r,hx,xz,ma,band,hit⟩ eq
    exact ⟨sp,hp,vp,x,z,r,hx,xz,am_move w ma am_refl eq am_refl,band,hit⟩
  · rintro l p r s ⟨sp,bp⟩ ⟨sr,br⟩ ⟨ss,bs⟩ pr ps rs
    obtain ⟨q,hq,hp,cq⟩ := all p sp
    obtain ⟨a,ha,hr,ca⟩ := all r sr
    obtain ⟨b,hb,hs,cb⟩ := all s ss
    exact op_clean_thin_same w two hf nf df fk uv pc pow cp mc hp hr hs bp br bs
      hq ha hb pr ps rs cq ca cb
  intro p sp
  obtain ⟨q,hq,⟨hp,vp,a,x,b,n,band,fa,xx,be,pq⟩,_⟩ := all p sp
  have ag : OPResidueBand Q e o g a := ⟨band.1,band.2.1,within_trans w band.2.2 kg⟩
  obtain ⟨l,r,z,bl,hr,rz,ml,ra,az⟩ := op_many_label w hm nm hB mb ag
  exact ⟨l,bl,sp,hp,vp,r,z,a,hr,rz,ml,band,band.1,ra,az,x,b,n,fa,xx,be,⟨q,hq,pq⟩⟩

/-- Apply this charge to the square of a prime. -/
theorem op_clean_cost_two {F B C : X} {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F)
    (nf : ¬ SameRow Q F o) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (pc : CountPrime Q e o c) (cc : am_mul Q e o c c C)
    (mc : Smaller Q e o m C) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hB : rc_count Q e o B) (mb : am_mul Q e o m B g)
    (kg : Within Q e o k g) (db : am_mul Q e o d B j)
    (prod : OPRowProduct Q e o S i y)
    (all : ∀ p, S p → ∃ q, rc_count Q e o q ∧ OPNestHit Q e o F k v p q ∧ CountDvd Q e o C q) :
    Within Q e o i j := by
  exact op_clean_cost_power w two hf nf df fk uv pc
    (rpow_succ (rpow_one w (cd_axis w pc.1)) two cc) ⟨c,pc.1,cc⟩ mc hm nm hB mb kg db prod all

#print axioms op_clean_cost_power
#print axioms op_clean_cost_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
