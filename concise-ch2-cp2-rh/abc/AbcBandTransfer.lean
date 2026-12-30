import AbcBandReading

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

/-- At cutoff zero the rough part retains every prime. -/
theorem abc_band_all (w : rw_marked Q e o f M D P)
    (rough : AbcFoldRough Q e o o n t) : AbcRadical Q e o n t := by
  refine ⟨rough.1,?_⟩
  intro j hj
  constructor
  · intro tj p hp np cover pn
    exact (rough.2 j hj).mp tj p ((count_image_prime w hp np).mpr cover) pn
      ⟨p,hp,np,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩
  intro all
  exact (rough.2 j hj).mpr fun p hp pn _ =>
    all p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp) pn

/-- Every original sum has a test at a cube. The height does not
    decrease and the old product divides the new gap. -/
theorem abc_band_send (w : rw_marked Q e o f M D P)
    (deg : AbcBandDegree Q e d) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (point : AbcPoint Q e o a b c n r) :
    ∃ x y z l s m, AbcPoint Q e o x y z l s ∧ AbcBand Q e o m z l ∧
      AbcBandFactors Q e o y m ∧ Within Q e o c z ∧ CountDvd Q e o n y := by
  have ho : rc_count Q e o o := rc_null am_refl
  obtain ⟨t,ht,nt,per,_⟩ := abc_fold_minimum w ho
  obtain ⟨x,y,z,l,s,im,_⟩ := abc_fold_send w ht nt per hd nd point
  obtain ⟨pair,ny,_⟩ := abc_fold_read w im
  obtain ⟨_,_,hl,nl,_⟩ := abc_positive w im.1
  obtain ⟨_,cut⟩ := abc_fold_prefix w ho
  obtain ⟨u,rough,_⟩ := abc_fold_rough w ho cut hl nl im.1.2.2.2.2.2.2.2
  obtain ⟨hx,hy,nx,ny',cop,add,prod,_⟩ := im.1
  have trial : AbcFoldTrial Q e o o d x y z l u := ⟨hx,hy,nx,ny',cop,add,prod,pair,rough⟩
  obtain ⟨m,band,fact⟩ := abc_band_trial w deg nd trial
  exact ⟨x,y,z,l,s,m,im.1,band,fact,im.2.1,ny⟩

/-- It suffices to supply a common estimate on cubes whose product
    of the three terms has no prime above the cube root. -/
def AbcBandBound (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ I, rc_count Q e o I ∧ (¬ SameRow Q I o) ∧
      ∀ a b c n r m, AbcPoint Q e o a b c n r → AbcBand Q e o m c n →
        AbcEstimate Q e o c r k I

theorem abc_band_bound (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcBandBound Q e o := by
  constructor
  · intro all k hk nk
    obtain ⟨I,hI,nI,each⟩ := all k hk nk
    exact ⟨I,hI,nI,fun a b c n r _ point _ x y z => each a b c n r x y z point⟩
  intro all
  have ho : rc_count Q e o o := rc_null am_refl
  obtain ⟨d,deg,hd,nd⟩ := abc_band_degree w
  obtain ⟨_,base,cut,_⟩ := abc_fold_base w ho
  obtain ⟨_,ht,nt,per,_⟩ := abc_fold_minimum w ho
  refine (abc_fold_iff w ho base cut ht nt per hd nd).mpr ?_
  intro k hk nk
  obtain ⟨I,hI,nI,each⟩ := all k hk nk
  refine ⟨I,hI,nI,?_⟩
  intro x y z n r trial
  obtain ⟨m,band,_⟩ := abc_band_trial w deg nd trial
  obtain ⟨hx,hy,nx,ny,cop,add,prod,_,rough⟩ := trial
  exact each x y z n r m ⟨hx,hy,nx,ny,cop,add,prod,abc_band_all w rough⟩ band

#print axioms abc_band_all
#print axioms abc_band_send
#print axioms AbcBandBound
#print axioms abc_band_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
