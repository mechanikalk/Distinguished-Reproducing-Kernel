import ThermalCold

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

/-- For count gain m, the same threshold 2(m+1) works for the
    weighted shell response of every output. The expression is
    positive even when the upper bound holds. -/
theorem thermal_uniform (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (me : IntrinsicSum Q m e k) (kk : IntrinsicSum Q k k n)
    (ky : K y y x) (kd : K x x d) (curve : ResponseShell Q e o L d j)
    (amp : Amplitude Q e o K x o p) (mj : am_mul Q e o m j z)
    (zb : rpow_at Q e o z b v) (pa : rpow_at Q e o p a u) (vu : am_mul Q e o v u s) :
    ro_positive Q e o s ∧
      (¬ SameRow Q b o → ∀ c, am_mul Q e o n b c → ro_less Q e o c a → ro_less Q e o s e) := by
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have td := thermal_floor w k' two ky kd
  have ed := ro_trans w (roc_next w two) td
  obtain ⟨_,_,J,_,_,eq,pos,lt,_⟩ := thermal_bounds w k' l' kd
  have Jj := am_rev ((eq j).mp curve)
  have pj := ro_pos_transfer w (pos ed) Jj
  have jd := ro_lt_rows w lt Jj am_refl
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  have pz := ro_times w pm pj mj
  have pp := ((thermal_amplitude w k' kd).2 p amp).1
  refine ⟨ro_times w (rpow_positive w pz zb) (rpow_positive w pp pa) vu,?_⟩
  intro nb c prod ca
  have rd := (compact_entries w k').1 _ _ _ kd
  have pd := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) ed)
  obtain ⟨l,_,dm,_⟩ := rpow_total w rd cm
  obtain ⟨i,md,_⟩ := am_total w (ad_axis w mj) d
  obtain ⟨h,dl,_⟩ := am_total w rd l
  have zi := (ro_dilate w pm mj md).mp jd
  have ih := (ro_dilate w pd (aq_comm w md rd) dl).mp (thermal_dominate w two td dm)
  exact thermal_cooling w k' kd ed pz (rpow_succ dm me dl) (ro_trans w zi ih)
    kk nb prod ca amp zb pa vu

/-- For fixed a,b the first output has a count gain that defeats
    strict suppression. This prevents exchanging the two quantifiers
    in the limit, even at the first output. -/
theorem thermal_countergain (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o) :
    ∃ m p v u s, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ Amplitude Q e o K e o p ∧
      rpow_at Q e o m b v ∧ rpow_at Q e o p a u ∧ am_mul Q e o v u s ∧
      ¬ ro_less Q e o s e := by
  have ko := (k' o o e).mpr (ac_unit w (ap_zero w o)).1
  obtain ⟨d,kd,pd⟩ := (compact_entries w k').2.2 e
  obtain ⟨r,xx,_⟩ := ap_total w e e
  obtain ⟨i,ei,_,iz⟩ := thermal_output w k' ko xx
  have er := (rc_add_zero w (iz.mpr am_refl)).mp ei
  obtain ⟨t,plus,c,tt,tc⟩ := (hs_compact w).mp ((k' _ _ _).mp kd)
  have et := (shell_equations (m:=o) w xx).1.mp plus
  have two := (ag_rows w am_refl (am_rev er) am_refl).mp et
  have ct := rc_succ (count_one w) two
  have cd := count_mul w ct (count_mul w ct ct tt) tc
  obtain ⟨m,rm,da,_⟩ := rpow_total w (am_star_axis w (rc_self w cd)) ca
  have cm : rc_count Q e o m := by
    refine rpow_induct da (fun _ y => rc_count Q e o y) ?_ ?_
    · exact fun _ _ _ ye => count_move w (count_one w) (am_rev ye)
    exact fun _ _ _ _ _ cy _ xy => count_mul w cd cy xy
  have pm := rpow_positive w pd da
  obtain ⟨p,v,u,s,amp,mb,pa,vu,_⟩ := thermal_finite w k' e ca cb pm
  refine ⟨m,p,v,u,s,cm,pm.2,amp,mb,pa,vu,?_⟩
  obtain ⟨pp,g,pg,gd⟩ := (thermal_amplitude w k' kd).2 p amp
  obtain ⟨B,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  obtain ⟨V,_,mB,_⟩ := rpow_total w rm (count_add w cb cb bb)
  intro se
  have vm := (thermal_square_test w pm pp pg gd bb mb pa vu mB da).mp se
  obtain ⟨j,cj,je⟩ := (rc_cases cb).resolve_left nb
  obtain ⟨l,jb⟩ := (an_group w).reversible.toProbeSum.total j b
  have eB : ro_less Q e o e B :=
    ⟨l,ro_rise w (roc_nonnegative w cj) ⟨roc_nonnegative w cb,nb⟩ jb,
      az_rotate w (an_swap w je) jb bb⟩
  rcases ro_cases w a with ao|na
  · have em := rpow_congr w (rpow_zero da.1) da am_refl (am_rev ao)
    have ev := rpow_congr w (rpow_unit w (rpow_count mB)) mB em am_refl
    exact ro_strict w vm (am_trans (am_rev ev) em)
  have ed := ro_trans w (roc_next w two) (thermal_floor w k' two ko kd)
  exact ro_reverse w vm (rpow_increasing w (rpow_above w ed da na) (rpow_one w rm) mB eB)

/-- Produce the common threshold, a nonempty range beyond the threshold
    and all factors for each output, including at finite warm ratios. -/
theorem thermal_shell_cold (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ k n, IntrinsicSum Q m e k ∧ IntrinsicSum Q k k n ∧ rc_count Q e o n ∧
    ∀ b, rc_count Q e o b → ¬ SameRow Q b o →
    ∃ c, am_mul Q e o n b c ∧ (∃ a, rc_count Q e o a ∧ ro_less Q e o c a) ∧
    ∀ a, rc_count Q e o a → ∀ y x, K y y x →
      (∃ d j p z v u s, K x x d ∧ ResponseShell Q e o L d j ∧
        Amplitude Q e o K x o p ∧ am_mul Q e o m j z ∧ rpow_at Q e o z b v ∧
        rpow_at Q e o p a u ∧ am_mul Q e o v u s) ∧
      ∀ d j p z v u s, K x x d → ResponseShell Q e o L d j →
        Amplitude Q e o K x o p → am_mul Q e o m j z → rpow_at Q e o z b v →
        rpow_at Q e o p a u → am_mul Q e o v u s →
        ro_positive Q e o s ∧ (ro_less Q e o c a → ro_less Q e o s e) := by
  intro m cm nm
  obtain ⟨k,me⟩ := (an_group w).reversible.toProbeSum.total m e
  obtain ⟨n,kk⟩ := (an_group w).reversible.toProbeSum.total k k
  have ck := rc_succ cm me
  have cn := count_add w ck ck kk
  refine ⟨k,n,me,kk,cn,?_⟩
  intro b cb nb
  obtain ⟨c,prod,_⟩ := am_total w (am_star_axis w (rc_self w cn)) b
  obtain ⟨h,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  refine ⟨c,prod,⟨h,rc_succ (count_mul w cn cb prod) ce,roc_next w ce⟩,?_⟩
  intro a ca y x ky
  constructor
  · obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 x
    obtain ⟨_,_,j,_,_,curve,pos,_,bounds⟩ := thermal_bounds w k' l' kd
    have pj := pos (bounds y ky).2.1
    obtain ⟨z,mj,_⟩ := am_total w (am_star_axis w (rc_self w cm)) j
    obtain ⟨p,v,u,s,amp,zb,pa,vu,_⟩ :=
      thermal_finite w k' x ca cb (ro_times w ⟨roc_nonnegative w cm,nm⟩ pj mj)
    exact ⟨d,j,p,z,v,u,s,kd,(curve j).mpr am_refl,amp,mj,zb,pa,vu⟩
  intro d j p z v u s kd curve amp mj zb pa vu
  obtain ⟨ps,test⟩ := thermal_uniform w k' l' cm nm me kk ky kd curve amp mj zb pa vu
  exact ⟨ps,test nb c prod⟩

#print axioms thermal_uniform
#print axioms thermal_countergain
#print axioms thermal_shell_cold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
