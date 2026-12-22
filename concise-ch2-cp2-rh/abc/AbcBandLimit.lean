import AbcBandFactors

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

theorem abc_band_limit (w : rw_marked Q e o f M D P)
    (fac : AbcBandFactors Q e o y j) (ny : ¬ SameRow Q y o)
    (hp : CountPrime Q e o p) (py : CountDvd Q e o p y) : Within Q e o p j := by
  obtain ⟨b,l,s,t,g,h,hb,hl,hs,ht,bl,st,gh,bj,lj,sj,tj⟩ := fac
  have ng : ¬ SameRow Q g o := fun go => ny ((am_zero w gh).mpr (.inl go))
  have nh : ¬ SameRow Q h o := fun ho => ny ((am_zero w gh).mpr (.inr ho))
  rcases count_euclid w hp (count_mul w hb hl bl) (count_mul w hs ht st) gh py with pg|ph
  · rcases count_euclid w hp hb hl bl pg with pb|pl
    · exact within_trans w (divisor_within w hp.1
        (fun bo => ng ((am_zero w bl).mpr (.inl bo))) pb) bj
    exact within_trans w (divisor_within w hp.1
      (fun lo => ng ((am_zero w bl).mpr (.inr lo))) pl) lj
  rcases count_euclid w hp hs ht st ph with ps|pt
  · exact within_trans w (divisor_within w hp.1
      (fun so => nh ((am_zero w st).mpr (.inl so))) ps) sj
  exact within_trans w (divisor_within w hp.1
    (fun to' => nh ((am_zero w st).mpr (.inr to'))) pt) tj

/-- Use the same cutoff at all three terms. No bound on the
    multiplicity of a prime is needed for its first occurrence. -/
def AbcBand (Q : X → X → Prop) (e o m c n : X) : Prop :=
  rc_count Q e o m ∧ (∃ v, am_mul Q e o m m v ∧ am_mul Q e o m v c) ∧
    ∀ p, CountPrime Q e o p → CountDvd Q e o p n → Within Q e o p m

theorem abc_band_roots (w : rw_marked Q e o f M D P) {N R : X}
    (deg : AbcBandDegree Q e d) (root : AbcPoint Q e o a b c N R)
    (ax : rpow_at Q e o a d x) (cz : rpow_at Q e o c d z)
    (out : AbcPoint Q e o x y z n r) :
    ∃ m, AbcBand Q e o m z n ∧ AbcBandFactors Q e o y m := by
  obtain ⟨hc,nc,_⟩ := abc_positive w root
  obtain ⟨ha,hb,na,nb,_,add,_⟩ := root
  obtain ⟨hx,hy,_,ny,_,sum,⟨_,prod,last⟩,_⟩ := out
  obtain ⟨m,v,hm,mm,mv,am,cm,fac⟩ := abc_band_factors w deg ha hc na ⟨b,hb,nb,add⟩ ax cz sum
  refine ⟨m,⟨hm,⟨v,mm,mv⟩,?_⟩,fac⟩
  intro p hp pn
  rcases (abc_support_product w hx hy (count_add w hx hy sum) prod last hp).mp pn with px|py|pz
  · exact within_trans w (divisor_within w hp.1 na (abc_prime_of_power w hp ha ax px)) am
  · exact abc_band_limit w fac ny hp py
  exact within_trans w (divisor_within w hp.1 nc (abc_prime_of_power w hp hc cz pz)) cm

theorem abc_band_trial (w : rw_marked Q e o f M D P) {H : X}
    (deg : AbcBandDegree Q e d) (nd : ¬ SameRow Q d o)
    (trial : AbcFoldTrial Q e o H d x y z n t) :
    ∃ m, AbcBand Q e o m z n ∧ AbcBandFactors Q e o y m := by
  obtain ⟨_,_,_,_,_,_,root,ax,cz,_⟩ := abc_fold_roots w trial nd
  obtain ⟨_,point⟩ := abc_fold_trial w trial
  exact abc_band_roots w deg root ax cz point

#print axioms abc_band_limit
#print axioms AbcBand
#print axioms abc_band_roots
#print axioms abc_band_trial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
