import ThermalScale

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

/-- Compare both orders using only the diagonal and the diagonal
    times spread for each point, and trial values j, i. -/
def ShellOrders (Q : X → X → Prop) (e o d c j a b i J : X) : Prop :=
  (∃ u v, am_mul Q e o d i u ∧ am_mul Q e o b j v ∧ IntrinsicSum Q u v J) ∧
  (∃ u v, am_mul Q e o a j u ∧ am_mul Q e o c i v ∧ IntrinsicSum Q u v J)

/-- The product occurs on the same geometry. The two orders of
    multiplication recover precisely its measured curvature. -/
theorem thermal_join (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rx : ShellRow Q e o K L x h t d c j) (ry : ShellRow Q e o K L y k s a b i) :
    ∃ z H T E C J, ShellRow Q e o K L z H T E C J ∧
      am_mul Q e o h k H ∧ am_mul Q e o t s T ∧
      am_mul Q e o d a E ∧ am_mul Q e o c b C ∧
      ShellOrders Q e o d c j a b i J := by
  obtain ⟨ht,hh,hc,cj⟩ := thermal_coefficients w k' l' rx
  obtain ⟨ks,kk,kb,bi⟩ := thermal_coefficients w k' l' ry
  have rc := am_closed w hh (ad_axis w hh)
  have rb := am_closed w kk (ad_axis w kk)
  have rd := am_closed w hc rc
  have ra := am_closed w kb rb
  obtain ⟨H,hk,_⟩ := am_total w (ad_axis w hh) k
  obtain ⟨z,hz⟩ := thermal_realize w rx.1 ry.1 hk
  obtain ⟨C,cb,_⟩ := am_total w rc b
  obtain ⟨E,da,_⟩ := am_total w rd a
  have HH := aq_quad w hh kk hk hk cb
  have HC := aq_quad w hc kb hk cb da
  have kz := (k' _ _ _).mpr ((hs_compact w).mpr ⟨H,hz,C,HH,HC⟩)
  obtain ⟨G,T,B,J,⟨gz,read,_,dt,curve⟩,gg,_,bj,_⟩ := thermal_probe w k' l' kz
  have gh := hs_unique w gz hz
  have bc := am_congr w gg HH gh gh
  have dt' := am_move w dt am_refl am_refl bc
  have rz : ShellRow Q e o K L z H T E C J := ⟨hz,read,kz,dt',curve⟩
  have HT := (thermal_coefficients w k' l' rz).1
  obtain ⟨l,tl,_⟩ := am_total w (ad_axis w (am_reverse w ht)) s
  have hl := aq_quad w ht ks hk tl am_one_left
  have ts := am_move w tl am_refl am_refl ((am_cancel w (compact_positive w hz).2 hl HT).mpr am_refl)
  have CJ := (ag_rows w bc am_refl am_refl).mp bj
  exact ⟨z,H,T,E,C,J,rz,hk,ts,da,cb,thermal_cross w cj bi rb rd cb da CJ,
    thermal_cross w bi cj rc ra (aq_comm w cb rb) (aq_comm w da ra) CJ⟩

/-- Any nonzero measured reference shell suffices. Comparing the two
    orders with an arbitrary trial value l reduces to i j = i l. -/
theorem thermal_order_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rx : ShellRow Q e o K L x h t d c j) (ry : ShellRow Q e o K L y k s a b i)
    (ni : ¬ SameRow Q i o) (l : X) :
    (∃ J, ShellOrders Q e o d c l a b i J) ↔ SameRow Q l j := by
  constructor
  · rintro ⟨J,⟨u,v,di,bl,uv⟩,⟨p,q,al,ci,pq⟩⟩
    obtain ⟨_,hh,hc,cj⟩ := thermal_coefficients w k' l' rx
    obtain ⟨_,kk,kb,bi⟩ := thermal_coefficients w k' l' ry
    have rc := am_closed w hh (ad_axis w hh)
    have rb := am_closed w kk (ad_axis w kk)
    have rj := az_diff_axis w rc (am_closed w hc rc) cj
    have ri := az_diff_axis w rb (am_closed w kb rb) bi
    obtain ⟨r,ji,_⟩ := am_total w rj i
    obtain ⟨n,il,_⟩ := am_total w ri l
    have qr := ad_right w (an_group w) cj ci ji di
    have vn := ad_right w (an_group w) bi bl il al
    have vr := az_difference w uv (an_swap w pq) qr
    exact (am_cancel w ni il (aq_comm w ji ri)).mpr ((an_group w).cancel vn vr am_refl)
  intro lj
  obtain ⟨_,_,_,_,_,J,_,_,_,_,_,⟨u,v,di,bj,uv⟩,⟨p,q,aj,ci,pq⟩⟩ := thermal_join w k' l' rx ry
  exact ⟨J,⟨u,v,di,am_move w bj am_refl (am_rev lj) am_refl,uv⟩,
    p,q,am_move w aj am_refl (am_rev lj) am_refl,ci,pq⟩

/-- Calibrate at the actual output of the origin. At any other point,
    only the compact table and spread are needed for the order test. -/
theorem thermal_calibrate (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ k s a b i, ShellRow Q e o K L e k s a b i ∧ ro_positive Q e o i ∧
      ∀ x d, K x x d → ∃ h t c j, ShellRow Q e o K L x h t d c j ∧
        ∀ l, (∃ J, ShellOrders Q e o d c l a b i J) ↔ ResponseShell Q e o L d l := by
  have ko := (k' o o e).mpr (ac_unit w (ap_zero w o)).1
  obtain ⟨a,ka,_⟩ := (compact_entries w k').2.2 e
  obtain ⟨k,s,b,i,ry,_,_,_,_⟩ := thermal_probe w k' l' ka
  obtain ⟨_,_,_,_,_,single,pos,_,out⟩ := thermal_bounds w k' l' ka
  have pi := ro_pos_transfer w (pos (out o ko).2.1) (am_rev ((single i).mp ry.2.2.2.2))
  refine ⟨k,s,a,b,i,ry,pi,?_⟩
  intro x d kd
  obtain ⟨h,t,c,j,rx,_,_,_,curve⟩ := thermal_probe w k' l' kd
  exact ⟨h,t,c,j,rx,fun l => (thermal_order_iff w k' l' rx ry pi.2 l).trans (curve l).symm⟩

#print axioms ShellOrders
#print axioms thermal_join
#print axioms thermal_order_iff
#print axioms thermal_calibrate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
