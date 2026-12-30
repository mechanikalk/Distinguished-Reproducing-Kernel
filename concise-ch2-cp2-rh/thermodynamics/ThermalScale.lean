import ThermalUniform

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

variable {g A B C E F G H I J N R S T U V W Y Z : X}

/-- The form diagonal h, spread t, compact diagonal d and ball
    curvature j are measured separately. The coefficient c is the
    diagonal times the spread. -/
def ShellRow (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (x h t d c j : X) : Prop :=
  hs_pair Q e o true e x e x h ∧ (∃ q, hs_read Q e o true e x e o q t) ∧
    K x x d ∧ am_mul Q e o d t c ∧ ResponseShell Q e o L d j

theorem thermal_probe (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (kd : K x x d) :
    ∃ h t c j, ShellRow Q e o K L x h t d c j ∧ am_mul Q e o h h c ∧
      am_mul Q e o h c d ∧ IntrinsicSum Q c j d ∧
      ∀ b, ResponseShell Q e o L d b ↔ SameRow Q b j := by
  obtain ⟨r,h,c,q,t,_,j,_,xx,er,hh,hc,_,read,_,ht,_,_,_,_,_,_,_,_,_,_,_,cj,_,_,
    _,_,_,_,_,⟨_,_,_,_,curve⟩,_⟩ := thermal_reading w k' l' kd
  have rc := am_closed w hh (ad_axis w hh)
  have dt := am_compose w (aq_comm w hc rc) ht (am_one_right w rc)
  exact ⟨h,t,c,j,⟨(shell_equations (m:=o) w xx).1.mpr er,⟨q,read⟩,kd,dt,
    (curve j).mpr am_refl⟩,hh,hc,cj,curve⟩

/-- All four coefficients are forced for every representative. -/
theorem thermal_coefficients (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (row : ShellRow Q e o K L x h t d c j) :
    am_mul Q e o h t e ∧ am_mul Q e o h h c ∧ am_mul Q e o h c d ∧ IntrinsicSum Q c j d := by
  obtain ⟨hx,⟨_,read⟩,kd,dt,curve⟩ := row
  obtain ⟨H,T,C,J,⟨hx',⟨_,rd'⟩,_,dt',_⟩,hh,hc,cj,single⟩ := thermal_probe w k' l' kd
  have ht := am_reverse w (radial_inverse w hx read)
  have ht' := am_reverse w (radial_inverse w hx rd')
  have tT := (am_cancel w (compact_positive w hx).2 ht ht').mpr am_refl
  have Cc := am_congr w dt' dt am_refl (am_rev tT)
  have Hh := hs_unique w hx' hx
  exact ⟨ht,am_move w hh Hh Hh Cc,am_move w hc Hh Cc am_refl,
    (ag_rows w Cc (am_rev ((single j).mp curve)) am_refl).mp cj⟩

/-- A product of form diagonals occurs on an actual point. Its
    excess over one is r + h s, a sum of nonnegative quantities. -/
theorem thermal_realize (w : rw_marked Q e o f M D P)
    (hx : hs_pair Q e o true e x e x h) (ky : hs_pair Q e o true e y e y k)
    (hk : am_mul Q e o h k H) : ∃ z, hs_pair Q e o true e z e z H := by
  obtain ⟨r,er,nr⟩ := (shell_compact_range w).mp ⟨x,hx⟩
  obtain ⟨s,es,ns⟩ := (shell_compact_range w).mp ⟨y,ky⟩
  obtain ⟨i,hs,_⟩ := am_total w (ad_axis w hk) s
  obtain ⟨j,ri⟩ := (an_group w).reversible.toProbeSum.total r i
  have hi := ag_distrib w es (am_one_right w (ad_axis w hk)) hs hk
  exact (shell_compact_range w).mpr
    ⟨j,az_rotate w er ri hi,ro_add w nr (ro_product w (compact_positive w hx).1 ns hs) ri⟩

/-- Off-diagonal entry of the product in one order. -/
theorem thermal_cross (w : rw_marked Q e o f M D P)
    (cj : IntrinsicSum Q c j d) (bi : IntrinsicSum Q b i a)
    (br : Aligned Q e b) (dr : Aligned Q e d)
    (cb : am_mul Q e o c b C) (da : am_mul Q e o d a E)
    (CJ : IntrinsicSum Q C J E) :
    ∃ u v, am_mul Q e o d i u ∧ am_mul Q e o b j v ∧ IntrinsicSum Q u v J := by
  obtain ⟨l,db,_⟩ := am_total w dr b
  obtain ⟨u,di,_⟩ := am_total w dr i
  obtain ⟨v,bj,_⟩ := am_total w br j
  have lu := ag_distrib w bi db di da
  have Cv := ag_distrib w cj (aq_comm w cb br) bj (aq_comm w db br)
  exact ⟨u,v,di,bj,az_difference w lu CJ Cv⟩

#print axioms ShellRow
#print axioms thermal_probe
#print axioms thermal_coefficients
#print axioms thermal_realize
#print axioms thermal_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
