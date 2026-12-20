import ThermalCooling

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

/-- Suppression of the relative point response at small positive ratios
    b/a. For each positive count gain m, one threshold n must work
    throughout n b < a. The power relations carry the count conditions. -/
def ColdVanishes (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (x : X) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ n, rc_count Q e o n ∧ ∀ a b c p v u s, ¬ SameRow Q b o →
      am_mul Q e o n b c → ro_less Q e o c a → Amplitude Q e o K x o p →
      rpow_at Q e o m b v → rpow_at Q e o p a u → am_mul Q e o v u s →
      ro_less Q e o s e

/-- At every finite pair of counts the factors exist and their product
    is positive, for every point and every positive gain. -/
theorem thermal_finite (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (x : X) (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (pm : ro_positive Q e o m) :
    ∃ p v u s, Amplitude Q e o K x o p ∧ rpow_at Q e o m b v ∧
      rpow_at Q e o p a u ∧ am_mul Q e o v u s ∧ ro_positive Q e o s := by
  obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 x
  obtain ⟨⟨p,amp⟩,all⟩ := thermal_amplitude w k' kd
  obtain ⟨pp,g,pg,_⟩ := all p amp
  obtain ⟨v,rv,mb,_⟩ := rpow_total w (am_star_axis w (ro_self w pm.1)) cb
  obtain ⟨u,_,pa,_⟩ := rpow_total w (ad_axis w pg) ca
  obtain ⟨s,vu,_⟩ := am_total w rv u
  exact ⟨p,v,u,s,amp,mb,pa,vu,ro_times w (rpow_positive w pm mb) (rpow_positive w pp pa) vu⟩

/-- A single power above two exactly characterizes suppression. The
    necessity test uses gain two and denominator one. Sufficiency gives
    the threshold 2 k m when D^k > 2. -/
theorem thermal_cold_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (kd : K x x d) (two : IntrinsicSum Q e e t) :
    ColdVanishes Q e o K x ↔ ∃ k h, rpow_at Q e o d k h ∧ ro_less Q e o t h := by
  have et := roc_next w two
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) two
  have rt := am_star_axis w (ro_self w pt.1)
  have rd := (compact_entries w k').1 _ _ _ kd
  have total := (an_group w).reversible.toProbeSum.total
  constructor
  · intro cold
    obtain ⟨n,cn,test⟩ := cold t (rc_succ (count_one w) two) pt.2
    obtain ⟨a,ne⟩ := total n e
    have ca := rc_succ cn ne
    obtain ⟨p,v,u,s,amp,tv,pa,vu,_⟩ := thermal_finite w k' x ca (count_one w) pt
    have se := test a e n p v u s (am_one_live w) (am_one_right w (am_star_axis w (rc_self w cn)))
      (roc_next w ne) amp tv pa vu
    obtain ⟨pp,g,pg,gd⟩ := (thermal_amplitude w k' kd).2 p amp
    obtain ⟨i,tt,_⟩ := am_total w rt t
    obtain ⟨h,_,da,_⟩ := rpow_total w rd ca
    have pow := rpow_add w (rpow_one w rt) (rpow_one w rt) two tt
    have ih := (thermal_square_test w pt pp pg gd two tv pa vu pow da).mp se
    exact ⟨a,h,da,ro_trans w ((ro_dilate w pt (am_one_right w rt) tt).mp et) ih⟩
  rintro ⟨k,h,dk,th⟩ m cm nm
  have ed : ro_less Q e o e d := by
    obtain ⟨r,xx,_⟩ := ap_total w x x
    obtain ⟨z,plus,cube⟩ := (hs_compact w).mp ((k' _ _ _).mp kd)
    have er := (shell_equations (m:=o) w xx).1.mp plus
    have one : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
    obtain ⟨i,ei,ni,_⟩ := cube_loss w (ro_unit w).1 (compact_positive w plus) one cube er (ro_diag w xx)
    rcases ro_cases w i with io|nz
    · have eh := rpow_congr w (rpow_unit w (rpow_count dk)) dk ((rc_add_zero w io).mp ei) am_refl
      exact False.elim (ro_strict w (ro_trans w et th) eh)
    exact ⟨i,⟨ni,nz⟩,ei⟩
  have ck := rpow_count dk
  obtain ⟨l,km,_⟩ := am_total w (am_star_axis w (rc_self w ck)) m
  have cl := count_mul w ck cm km
  obtain ⟨z,_,hm,_⟩ := rpow_total w (rpow_axis w dk) cm
  obtain ⟨n,ll⟩ := total l l
  exact ⟨n,count_add w cl cl ll,fun _ _ _ _ _ _ _ =>
    thermal_cooling w k' kd ed ⟨roc_nonnegative w cm,nm⟩ (thermal_iterate w dk hm km)
      (thermal_dominate w two th hm) ll⟩

/-- The origin survives. Every actual output is suppressed, so no
    nonempty collection of survivors can retain even one diagonal
    output per point. No time evolution or closure axiom is imposed. -/
theorem thermal_survival (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) :
    ¬ ColdVanishes Q e o K o ∧ (∀ y x, K y y x → ColdVanishes Q e o K x) ∧
    ¬ ∃ S : X → Prop, (∃ x, S x) ∧ (∀ x, S x → ¬ ColdVanishes Q e o K x) ∧
      ∀ x, S x → ∃ y, K x x y ∧ S y := by
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have gone : ∀ y x, K y y x → ColdVanishes Q e o K x := by
    intro y x ky
    obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 x
    exact (thermal_cold_iff w k' kd two).mpr
      ⟨e,d,rpow_one w ((compact_entries w k').1 _ _ _ kd),thermal_floor w k' two ky kd⟩
  refine ⟨?_,gone,?_⟩
  · intro cold
    have ko := (k' o o e).mpr (ac_unit w (ap_zero w o)).1
    obtain ⟨k,h,ek,th⟩ := (thermal_cold_iff w k' ko two).mp cold
    exact ro_strict w (ro_trans w (roc_next w two) th)
      (rpow_congr w (rpow_unit w (rpow_count ek)) ek am_refl am_refl)
  rintro ⟨S,⟨x,sx⟩,live,step⟩
  obtain ⟨y,ky,sy⟩ := step x sx
  exact live y sy (gone x y ky)

#print axioms ColdVanishes
#print axioms thermal_finite
#print axioms thermal_cold_iff
#print axioms thermal_survival
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
