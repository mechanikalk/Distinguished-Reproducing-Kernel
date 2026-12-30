import AbcMass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c k l n r x y W : X}

/-- At each positive index, the mass up to Y eventually admits
    a common bound strictly below Y for all its listings. -/
def AbcMassLimit (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o z Y →
        ∃ W, rc_count Q e o W ∧ Smaller Q e o W Y ∧ AbcAtMost Q e o W (AbcMass Q e o k Y)

/-- An exception at k supplies c distinct entries at k+1. The
    successor j of each index below c satisfies j r^(k+1) < c^(k+1). -/
theorem abc_mass_lift (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (kl : IntrinsicSum Q k e l)
    (ck : rpow_at Q e o c k x) (rl : rpow_at Q e o r l y)
    (yx : Smaller Q e o y x) (cap : AbcAtMost Q e o W (AbcMass Q e o l c)) :
    Within Q e o c W := by
  obtain ⟨hc,nc,_,_,hr,_⟩ := abc_positive w point
  have hx := abc_power_count w hc ck
  have hy := abc_power_count w hr rl
  obtain ⟨p,hp,cx⟩ := cd_mul w hc hx
  obtain ⟨q,_,cy⟩ := cd_mul w hc hy
  have qp := (abc_dilate w hy hx hc nc cy cx).mp yx
  refine cap c (fun i _ _ j => IntrinsicSum Q i e j) hc ?_ ?_
  · rintro i hi ⟨u,hu,nu,iu⟩
    obtain ⟨d,hd,du⟩ := (rc_cases hu).resolve_left nu
    obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
    have hj := rc_succ hi ij
    have jc : Within Q e o j c :=
      ⟨d,hd,an_swap w (az_rotate w du (an_swap w ij) (an_swap w iu))⟩
    obtain ⟨v,hv,jy⟩ := cd_mul w hj hy
    have vq := abc_mul_mono w hj hy jc (abc_within_self w y) jy cy
    have vp := (abc_order w hp hv).resolve_left
      (fun pv => read_no_back w qp (within_trans w pv vq))
    exact ⟨a,b,j,ij,hj,roc_live w hi ij,c,n,r,p,y,v,point,abc_within_self w c,
      rpow_succ ck kl cx,rl,jy,vp⟩
  exact fun _ _ _ _ _ _ _ _ ij gh _ _ jh => rc_injective w ij gh jh

/-- The threshold at the next index bounds every exceptional height
    at this index. A larger height would fill its entire mass bound. -/
theorem abc_mass_tail (w : rw_marked Q e o f M D P)
    (all : AbcMassLimit Q e o) : AbcTail Q e o := by
  intro k hk _
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨z,hz,nz,limit⟩ := all l (rc_succ hk kl) (roc_live w hk kl)
  refine ⟨z,hz,nz,?_⟩
  intro a b c n r i x y point ki ck ri yx
  have hc := (abc_positive w point).1
  refine (abc_order w hc hz).resolve_right ?_
  intro zc
  obtain ⟨W,_,Wc,cap⟩ := limit c hc zc
  have rl := rpow_move w ri am_refl ((an_group w).single ki kl) am_refl
  exact read_no_back w Wc (abc_mass_lift w point kl ck rl yx cap)

#print axioms AbcMassLimit
#print axioms abc_mass_lift
#print axioms abc_mass_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
