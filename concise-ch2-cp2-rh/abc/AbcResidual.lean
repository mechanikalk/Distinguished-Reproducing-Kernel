import AbcPack

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n s : X}

/-- The scaled gcd test converts n dividing sd into n dividing gd.
    Cancelling g then yields the entire divisibility image of u.
    Comparing the two generators themselves forces row uniqueness. -/
theorem abc_residual_data (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hs : rc_count Q e o s) :
    ∃ g u t, CountGCD Q e o n s g ∧ (¬ SameRow Q g o) ∧
      rc_count Q e o u ∧ (¬ SameRow Q u o) ∧ rc_count Q e o t ∧
      am_mul Q e o g u n ∧ am_mul Q e o g t s ∧ CountCoprime Q e o u t ∧
      (∀ d z, rc_count Q e o d → am_mul Q e o s d z →
        (CountDvd Q e o n z ↔ CountDvd Q e o u d)) ∧
      ∀ v, rc_count Q e o v →
        (∀ d z, rc_count Q e o d → am_mul Q e o s d z →
          (CountDvd Q e o n z ↔ CountDvd Q e o v d)) → SameRow Q u v := by
  obtain ⟨g,gcd⟩ := count_gcd w hn hs
  obtain ⟨u,hu,gu⟩ := gcd.2.1
  obtain ⟨t,ht,gt⟩ := gcd.2.2.1
  have ng : ¬ SameRow Q g o := fun go => nn ((am_zero w gu).mpr (.inl go))
  have nu : ¬ SameRow Q u o := fun uo => nn ((am_zero w gu).mpr (.inr uo))
  have cop : CountCoprime Q e o u t := by
    intro h hh du dt
    obtain ⟨k,hk,gh⟩ := cd_mul w gcd.1 hh
    have self := cd_self w gcd.1
    have kg := count_greatest w gcd hk (abc_dvd_product w self du gh gu)
      (abc_dvd_product w self dt gh gt)
    exact (am_cancel w ng gh (am_one_right w (cd_axis w gcd.1))).mpr
      (cd_antisymm w kg ⟨h,hh,gh⟩)
  have test : ∀ d z, rc_count Q e o d → am_mul Q e o s d z →
      (CountDvd Q e o n z ↔ CountDvd Q e o u d) := by
    intro d z hd sd
    refine ⟨?_,fun ud => abc_dvd_product w gcd.2.2.1 ud gu sd⟩
    intro nz
    obtain ⟨x,_,nd⟩ := cd_mul w hn hd
    obtain ⟨y,_,gd⟩ := cd_mul w gcd.1 hd
    have rd := cd_axis w hd
    have ny := gcd.2.2.2 n d x z y hn hd (aq_comm w nd rd)
      (aq_comm w sd rd) (aq_comm w gd rd) ⟨d,hd,nd⟩ nz
    exact abc_dvd_cancel w ng gu gd ny hu
  refine ⟨g,u,t,gcd,ng,hu,nu,ht,gu,gt,cop,test,?_⟩
  intro v hv other
  obtain ⟨x,_,su⟩ := cd_mul w hs hu
  obtain ⟨y,_,sv⟩ := cd_mul w hs hv
  exact cd_antisymm w ((test v y hv sv).mp ((other v y hv sv).mpr (cd_self w hv)))
    ((other u x hu su).mp ((test u x hu su).mpr (cd_self w hu)))

/-- This also covers the zero multiplier, when every gap qualifies. -/
theorem abc_residual (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hs : rc_count Q e o s) :
    ∃ u, rc_count Q e o u ∧ (¬ SameRow Q u o) ∧
      ∀ d z, rc_count Q e o d → am_mul Q e o s d z →
        (CountDvd Q e o n z ↔ CountDvd Q e o u d) := by
  obtain ⟨_,u,_,_,_,hu,nu,_,_,_,_,test,_⟩ := abc_residual_data w hn nn hs
  exact ⟨u,hu,nu,test⟩

#print axioms abc_residual_data
#print axioms abc_residual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
