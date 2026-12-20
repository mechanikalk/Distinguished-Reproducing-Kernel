import AbcFoldPair
import AbcFoldCost
import AbcFoldCollect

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

variable {H I J K F T U V : X}

/-- Record both bases at the same positive gap. The entire initial
    product divides it, before raising the bases to degree d. -/
def AbcFoldImage (Q : X → X → Prop) (e o H d c n x y z m s : X) : Prop :=
  AbcPoint Q e o x y z m s ∧ Within Q e o c z ∧
    ∃ u v g, rc_count Q e o u ∧ rc_count Q e o v ∧ rc_count Q e o g ∧ (¬ SameRow Q g o) ∧
      IntrinsicSum Q u g v ∧ rpow_at Q e o u d x ∧ rpow_at Q e o v d z ∧
      CountDvd Q e o n g ∧ CountDvd Q e o g y ∧
      ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i H →
        CongruentCount Q e o i u e ∧ CongruentCount Q e o i v e

theorem abc_fold_read (w : rw_marked Q e o f M D P)
    (im : AbcFoldImage Q e o H d c n x y z m s) :
    AbcFoldPair Q e o H d x z ∧ CountDvd Q e o n y ∧
    ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i H → CountDvd Q e o i y := by
  obtain ⟨out,_,u,v,_,hu,hv,_,_,_,ux,vz,ng,gy,all⟩ := im
  have pair : AbcFoldPair Q e o H d x z := ⟨u,v,hu,hv,ux,vz,all⟩
  exact ⟨pair,cd_trans w ng gy,fun _ => abc_fold_small w out pair⟩

theorem abc_fold_apply (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (data : AbcFoldPower Q e o a b c n r d x y z m s)
    (sc : AbcFoldScale Q e o t k j V) (td : SameRow Q t d)
    (hI : rc_count Q e o I) (nI : ¬ SameRow Q I o) (IV : am_mul Q e o I V J)
    (bound : AbcEstimate Q e o z s j I) : AbcEstimate Q e o c r k J := by
  obtain ⟨u,l,p,hu,ut,kl,kt,pu,tl⟩ := sc
  exact abc_fold_transfer w point data hu ((ag_rows w am_refl am_refl td).mp ut) kl
    (am_move w kt am_refl td am_refl) pu hI nI (rpow_move w tl td am_refl am_refl) IV bound

/-- Supply one image that works simultaneously for all indices.
    The implication accepts any coefficient proved at the image. -/
theorem abc_fold_send (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (per : AbcFoldPeriod Q e o H t)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (point : AbcPoint Q e o a b c n r) :
    ∃ x y z m s, AbcFoldImage Q e o H d c n x y z m s ∧
      ∀ k j F I J, AbcFoldCost Q e o t d k j F → rc_count Q e o I → (¬ SameRow Q I o) →
        am_mul Q e o I F J → AbcEstimate Q e o z s j I → AbcEstimate Q e o c r k J := by
  obtain ⟨h,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨a',b',c',n',r',first⟩ := abc_fold_power w point ht nt
  obtain ⟨A,B,C,N,R,mid,na,_,up,down⟩ := abc_fold_collect w first.2.2.1 two
  have old := cd_trans w first.2.2.2.2.1 na
  have all : ∀ p, CountPrime Q e o p → Within Q e o p H → CountDvd Q e o p A :=
    fun _ hp sm => cd_trans w (abc_fold_hit w point nt per first hp sm) na
  obtain ⟨T,hT,td⟩ := cd_mul w ht hd
  obtain ⟨x,y,z,m,s,last,Cz,u,v,g,hu,hv,hg,ng,_,_,ug,ux,vz,Ag,gy,both⟩ :=
    abc_fold_finish w mid ht nt per all hd nd td
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  have cz := within_trans w (abc_radix_bound w nt hc nc first.2.1) (within_trans w up Cz)
  refine ⟨x,y,z,m,s,⟨last.2.2.1,cz,u,v,g,hu,hv,hg,ng,ug,ux,vz,cd_trans w old Ag,gy,both⟩,?_⟩
  intro k j F I J cost hI nI IJ bound
  obtain ⟨i,l,b,g',p,E,U,V,one,il,lb,bg,gp,tE,fin,VU⟩ := cost
  have ET := am_congr w tE td am_refl am_refl
  have extra := fin
  obtain ⟨_,_,_,_,_,_,_,_,EL⟩ := extra
  have TL := rpow_move w EL ET am_refl am_refl
  have hV := abc_power_count w hT TL
  have nV := abc_power_live w hT (aq_live w td nt nd) TL
  obtain ⟨K,hK,IV⟩ := cd_mul w hI hV
  have upper := abc_fold_apply w (abc_point_swap w mid) last fin ET hI nI IV bound
  have lower := down i l b g' p K il lb bg gp hK (aq_live w IV nI nV) upper
  exact abc_fold_apply w point first one am_refl hK (aq_live w IV nI nV)
    (am_compose w IV VU IJ) lower

#print axioms AbcFoldImage
#print axioms abc_fold_read
#print axioms abc_fold_apply
#print axioms abc_fold_send
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
