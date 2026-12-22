import AbcFirstCluster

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

variable {E H K Z : X}

/-- Without first making the even summand small, a single cube
    suffices as the upper endpoint. The lower endpoint is a power
    of the original height at the same degree for every sum. -/
def AbcFirstCube (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ d E k, IntrinsicSum Q e e d → rc_count Q e o E → rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ j p, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ rc_count Q e o p ∧ (¬ SameRow Q p o) ∧
      ∀ a b c, AbcFirstPoint Q e o d k a b c →
        ∃ u s v H, rpow_at Q e o c p u ∧ AbcEarlyHeight Q e o j u ∧
          am_mul Q e o u u s ∧ am_mul Q e o u s v ∧ rpow_at Q e o v E H ∧
          ∀ X', rc_count Q e o X' → (¬ SameRow Q X' o) →
            AbcFirstBand Q e o j u v X' → Smaller Q e o H X'

/-- One degree before the index and every starting sum. The same
    large divisor works for every gap and records its prime sources. -/
theorem abc_first_cube_source (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hE : rc_count Q e o E) :
    ∃ p, rc_count Q e o p ∧ (¬ SameRow Q p o) ∧
    (∃ l i t, IntrinsicSum Q E E l ∧ IntrinsicSum Q E l i ∧ IntrinsicSum Q i e t ∧
      rpow_at Q e o d t p) ∧
    ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
      ∃ j, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧
        (∀ l, IntrinsicSum Q k e l → ∃ i, IntrinsicSum Q j e i ∧ am_mul Q e o p l i) ∧
        ∀ a b c, AbcFirstPoint Q e o d k a b c →
          ∃ u s v H B, rpow_at Q e o c p u ∧ AbcEarlyHeight Q e o j u ∧
            am_mul Q e o u u s ∧ am_mul Q e o u s v ∧ rpow_at Q e o v E H ∧
            rc_count Q e o v ∧ Within Q e o c v ∧ rc_count Q e o B ∧ (¬ SameRow Q B o) ∧
            Smaller Q e o H B ∧ AbcFirstSource Q e o d a c B ∧
            AbcFirstProduct Q e o d j u v B := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,EE⟩ := plus E E
  obtain ⟨i,El⟩ := plus E l
  obtain ⟨t,it⟩ := plus i e
  have hi := count_add w hE (count_add w hE hE EE) El
  obtain ⟨p,m,hp,np,pow,_,_,tower⟩ := abc_first_tower w two (rc_succ hi it)
  refine ⟨p,hp,np,⟨l,i,t,EE,El,it,pow⟩,?_⟩
  intro k hk nk
  obtain ⟨j,hj,nj,grow,degree⟩ := tower k hk nk
  refine ⟨j,hj,nj,degree,?_⟩
  intro a b c hit
  have copy := hit
  obtain ⟨_,_,_,point,_⟩ := copy
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨y,hy,cc⟩ := cd_mul w hc hc
  obtain ⟨z,hz,cy⟩ := cd_mul w hc hy
  have ny := aq_live w cc nc nc
  have room := abc_first_cubic w hc (abc_first_above w point) cc cy
  obtain ⟨u,cp,hu,nu,_⟩ := abc_power w hc nc hp
  obtain ⟨s,yp,_⟩ := abc_power w hy ny hp
  obtain ⟨v,zp,hv,nv,_⟩ := abc_power w hz (aq_live w cy nc ny) hp
  obtain ⟨H,vE,_⟩ := abc_power w hv nv hE
  obtain ⟨B,W,hB,nB,_,ut,WB,source,force⟩ := grow.2 a b c z u v hit hz (.inl room) cp zp
  have ui := abc_first_cubic_power w hc nc cc cy cp zp EE El vE
  have cu := divisor_within w hc nu (abc_fold_divides w hc np cp)
  have eu := (abc_order w hu (count_one w)).resolve_left (fun ue =>
    read_no_back w (abc_first_above w point) (within_trans w cu ue))
  have HW := (abc_index_strict w hu eu ui ut).mp ⟨e,count_one w,am_one_live w,it⟩
  have cv := within_trans w cu (abc_power_mono w hc hz (abc_first_room_le w hc room) cp zp)
  have HB := (abc_order w hB (abc_power_count w hv vE)).resolve_left
    (fun BH => read_no_back w HW (within_trans w WB BH))
  obtain ⟨_,_,inner⟩ := grow.1 a b c u hit cp
  exact ⟨u,s,v,H,B,cp,abc_first_pick w hj inner,(rpow_product w cc cp cp).mp yp,
    (rpow_product w cy cp yp).mp zp,vE,hv,cv,hB,nB,HB,source,force⟩

theorem abc_first_cube (w : rw_marked Q e o f M D P) : AbcFirstCube Q e o := by
  intro d E k two hE hk nk
  obtain ⟨p,hp,np,_,all⟩ := abc_first_cube_source w two hE
  obtain ⟨j,hj,nj,_,send⟩ := all k hk nk
  refine ⟨j,p,hj,nj,hp,np,?_⟩
  intro a b c hit
  obtain ⟨u,s,v,H,B,cp,pick,uu,us,vE,hv,_,hB,_,HB,_,force⟩ := send a b c hit
  refine ⟨u,s,v,H,cp,pick,uu,us,vE,?_⟩
  intro X' hX nX gap
  have BX := divisor_within w hB nX (abc_first_product_band w hj force X' hX gap)
  exact (abc_order w hX (abc_power_count w hv vE)).resolve_left
    (fun XH => read_no_back w HB (within_trans w BX XH))

#print axioms AbcFirstCube
#print axioms abc_first_cube_source
#print axioms abc_first_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
