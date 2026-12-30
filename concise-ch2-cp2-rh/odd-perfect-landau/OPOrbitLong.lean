import OPOrbitMark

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


/-- A marked full power in C whose prime length exceeds m.
    The base also divides the half reading z. -/
def OPOrbitLarge (Q : X → X → Prop) (e o d r C z J m : X) : Prop :=
  ∃ l q j a i b h x, rc_count Q e o l ∧ IntrinsicSum Q l e r ∧ CountPrime Q e o q ∧
    Within Q e o J q ∧ CountDvd Q e o q C ∧ CountDvd Q e o q z ∧
    CountMultiplicity Q e o q C j ∧ rpow_at Q e o q j a ∧ DivisorRead Q e o a i b ∧
    rpow_at Q e o r x b ∧ IntrinsicSum Q j e h ∧ CountPrime Q e o h ∧
    (¬ CountDvd Q e o d h) ∧ CountDvd Q e o h l ∧ Smaller Q e o m h

/-- Short lengths at large bases use only mW labels independent of r.
    The remaining bases require at most J labels. -/
theorem op_orbit_long {A B Y K T V W C J H U F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (hg : rc_count Q e o g) (eg : Smaller Q e o e g) (dg : IntrinsicSum Q d g r)
    (pow : rpow_at Q e o r k A) (first : DivisorRead Q e o A h B)
    (be : IntrinsicSum Q B e Y) (zz : IntrinsicSum Q z z Y)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) (hz : rc_count Q e o z)
    (uz : am_mul Q e o u z n) (cn : CountDvd Q e o C n) (rows : OPFocusRows Q e o d r C H)
    (uj : Smaller Q e o u J) (hJ : rc_count Q e o J)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mm : IntrinsicSum Q m m K) (kk : IntrinsicSum Q K K T)
    (te : IntrinsicSum Q T e V) (vk : am_mul Q e o V K W)
    (mw : am_mul Q e o m W U) (sum : IntrinsicSum Q J U F)
    (high : Smaller Q e o F H) : OPOrbitLarge Q e o d r C z J m := by
  have hk := count_add w hm hm mm
  have hw := count_mul w (rc_succ (count_add w hk hk kk) te) hk vk
  have hU := count_mul w hm hw mw
  have hb := count_add w hJ hU sum
  obtain ⟨l,S,P',hl,le,prod,all⟩ := rows
  refine (op_orbit_inject w (OPOrbitLarge Q e o d r C z J m) hb prod
    (fun q sq => (all q sq).1) (OPOrbitTag Q e o r J W) ?_
    (fun q p _ _ sq sp left right ij =>
      op_orbit_tag w hw (all q sq).1 (all p sp).1 left right ij)).resolve_right (read_no_back w high)
  intro q sq
  obtain ⟨hq,qc,j,a,i,b,t,x,tj,full,power,rx,je,ht,ot,tl⟩ := all q sq
  rcases op_bound w hJ hq.1 with jq|qj
  · have qz := (count_euclid w hq hu hz uz (cd_trans w qc cn)).resolve_left
      (fun qu => read_no_back w uj (within_trans w jq (divisor_within w hq.1 nu qu)))
    rcases op_bound w ht.1 hm with tm|mt
    · have nj := (multiplicity_support w hq tj).mp qc
      have jm := (op_bound w hm (rpow_count full)).resolve_left (fun mj =>
        read_no_back w (show Smaller Q e o j t from ⟨e,count_one w,am_one_live w,je⟩)
          (within_trans w tm mj))
      have xw := op_orbit_mark w two hr hg eg dg pow first be zz hq qz full power rx je nj
        tm hm nm mm kk te vk
      obtain ⟨v,y,L,jw,vx,jy,hL,lb,jl⟩ :=
        op_orbit_label w hJ hm hw mw sum (rpow_count full) jm (rpow_count rx) xw
      exact .inr ⟨L,hL,lb,.inr ⟨jl,j,a,i,b,x,v,y,full,nj,power,rx,xw,jw,vx,jy⟩⟩
    exact .inl ⟨l,q,j,a,i,b,t,x,hl,le,hq,jq,qc,qz,tj,full,power,rx,je,ht,ot,tl,mt⟩
  have qb := (op_bound w hb hq.1).resolve_left
    (fun bq => read_no_back w qj (within_trans w ⟨U,hU,sum⟩ bq))
  exact .inr ⟨q,hq.1,qb,.inl ⟨qj,am_refl⟩⟩

#print axioms OPOrbitLarge
#print axioms op_orbit_long
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
