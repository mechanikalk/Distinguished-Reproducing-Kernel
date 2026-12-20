import ThermalReading
import ThermalPowers
import RHWhole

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

/-- A root-free test for the response of a curvature shell. For every
    positive gain m, compare (m J)^b with D^a beyond some diagonal.
    D comes from the compact table and J from the ball connection. -/
def ShellDecay (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (a b : X) : Prop :=
  ∀ m, ro_positive Q e o m → ∃ n, ro_positive Q e o n ∧
    ∀ x d j z v u, K x x d → ResponseShell Q e o L d j → ro_less Q e o n d →
      am_mul Q e o m j z → rpow_at Q e o z b v → rpow_at Q e o d a u →
        ro_less Q e o v u

/-- Extract both bounds from the same shell. Only the lower bound
    uses the fact that x is itself a diagonal output. -/
theorem thermal_bounds (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (kd : K x x d) :
    ∃ r c j, ap_value Q e o x x r ∧ IntrinsicSum Q c j d ∧
      (∀ b, ResponseShell Q e o L d b ↔ SameRow Q b j) ∧
      (ro_less Q e o e d → ro_positive Q e o j) ∧ ro_less Q e o j d ∧
      ∀ a, K a a x → ro_less Q e o r d ∧ ro_less Q e o e d ∧
        ∃ i, IntrinsicSum Q c i j ∧ ro_real_square Q e o i := by
  obtain ⟨r,h,c,_,_,_,j,_,xx,er,hh,hc,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cj,_,_,
    nj,jd,zero,_,_,⟨_,_,_,_,curve⟩,half⟩ := thermal_reading w k' l' kd
  have ph := ro_rise w (ro_diag w xx) (ro_unit w) (an_swap w er)
  have pc := ro_times w ph ph hh
  refine ⟨r,c,j,xx,cj,curve,?_,jd,?_⟩
  · intro ed
    refine ⟨nj,?_⟩
    intro jo
    have rz := (ah_anisotropic w xx).mpr (zero.mp jo)
    have eh := (rc_add_zero w rz).mp er
    have ec := am_congr w am_one_left hh eh eh
    exact ro_strict w ed (am_congr w am_one_left hc eh ec)
  intro a ax
  obtain ⟨v,ev,nv,_⟩ := thermal_output w k' ax xx
  have pr := ro_rise w nv (ro_unit w) (an_swap w ev)
  have high : ro_less Q e o e h := ⟨r,pr,er⟩
  have hc' := (ro_dilate w ph (am_one_right w (ad_axis w hh)) hh).mp high
  have ch := aq_comm w hc (am_closed w hh (ad_axis w hh))
  have cd := (ro_dilate w pc (am_one_right w (ad_axis w ch)) ch).mp high
  have hd := ro_trans w hc' cd
  exact ⟨ro_trans w (roc_next w (an_swap w er)) hd,ro_trans w high hd,(half a ax).2.1⟩

/-- Above any positive cutoff there is an actual diagonal output with a
    shell and both powers. This works for every positive scalar cutoff,
    even if the internal counts are bounded in the scalar order. -/
theorem thermal_far (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (pm : ro_positive Q e o m) (pn : ro_positive Q e o n) :
    ∃ y x d j z v u c i, K y y x ∧ K x x d ∧ ResponseShell Q e o L d j ∧
      ro_less Q e o n d ∧ ro_less Q e o e d ∧ ro_positive Q e o j ∧
      am_mul Q e o m j z ∧ rpow_at Q e o z b v ∧ rpow_at Q e o d a u ∧
      IntrinsicSum Q c j d ∧ IntrinsicSum Q c i j ∧ ro_real_square Q e o i := by
  obtain ⟨y,star,sq⟩ := pn.1
  have yy := norm_pair_axis w (p:=y) (n:=n) ⟨y,star,sq⟩
  have entries := (compact_entries w k').2.2
  obtain ⟨x,ky,_⟩ := entries y
  obtain ⟨h,plus,c,hh,hc⟩ := (hs_compact w).mp ((k' _ _ _).mp ky)
  have er := (shell_equations (m:=o) w yy).1.mp plus
  obtain ⟨s,_,xx,ns,_⟩ := thermal_radius_step w yy er hh hc
  obtain ⟨d,kd,pd⟩ := entries x
  obtain ⟨r,C,j,xr,cj,curve,pos,_,bounds⟩ := thermal_bounds w k' l' kd
  obtain ⟨rd,ed,i,ci,ni⟩ := bounds y ky
  have nd := ro_trans w (ro_lt_rows w ns am_refl (ap_unique w xx xr)) rd
  have pj := pos ed
  obtain ⟨z,mj,_⟩ := am_total w (am_star_axis w (ro_self w pm.1)) j
  obtain ⟨v,_,zb,_⟩ := rpow_total w (am_closed w mj (am_star_axis w (ro_self w pj.1))) cb
  obtain ⟨u,_,da,_⟩ := rpow_total w (am_star_axis w (ro_self w pd.1)) ca
  exact ⟨y,x,d,j,z,v,u,C,i,ky,kd,(curve j).mpr am_refl,nd,ed,pj,mj,zb,da,cj,ci,ni⟩

/-- Decay in the full positive scalar order holds exactly for b<a.
    For b≥a the gain 1+1 fails beyond every candidate cutoff. -/
theorem thermal_sharp (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o) :
    ShellDecay Q e o K L a b ↔ ro_less Q e o b a := by
  constructor
  · intro decay
    suffices impossible : ¬ ¬ ro_less Q e o b a by
      rcases ro_total w (rc_self w cb) (rc_self w ca) with eq|ba|ab
      · exact False.elim (impossible (fun lt => ro_strict w lt eq))
      · exact ba
      exact False.elim (impossible (ro_reverse w ab))
    intro no
    obtain ⟨m,two⟩ := (an_group w).reversible.toProbeSum.total e e
    have pm := ro_rise w (ro_unit w).1 (ro_unit w) two
    obtain ⟨n,pn,test⟩ := decay m pm
    obtain ⟨_,x,d,j,z,v,u,_,_,_,kd,curve,nd,ed,_,mj,zb,da,cj,ci,ni⟩ :=
      thermal_far w k' l' ca cb pm pn
    exact thermal_power_hot w no nb two ed cj ci ni mj zb da
      (test x d j z v u kd curve nd mj zb da)
  intro ba m pm
  obtain ⟨p,_,mb,_⟩ := rpow_total w (am_star_axis w (ro_self w pm.1)) cb
  have pp := rpow_positive w pm mb
  obtain ⟨n,pe⟩ := (an_group w).reversible.toProbeSum.total p e
  refine ⟨n,ro_rise w pp.1 (ro_unit w) pe,?_⟩
  intro x d j z v u kd curve nd mj zb da
  have pd := ro_trans w (roc_next w pe) nd
  have ed := ro_trans w (show ro_less Q e o e n from ⟨p,pp,an_swap w pe⟩) nd
  obtain ⟨_,_,J,_,_,unique,pos,lt,_⟩ := thermal_bounds w k' l' kd
  have eq := (unique j).mp curve
  exact thermal_power_cool w ba nb pm mb (ro_pos_transfer w (pos ed) (am_rev eq))
    (ro_lt_rows w lt (am_rev eq) am_refl) ed pd mj zb da

#print axioms ShellDecay
#print axioms thermal_bounds
#print axioms thermal_far
#print axioms thermal_sharp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
