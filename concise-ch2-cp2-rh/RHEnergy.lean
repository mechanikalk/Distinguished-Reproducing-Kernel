import RHRadial

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n a v g r z t h k y b : X}

/-- The flux update and then the position update add z times the mass
    increment and the edge energy to the old pairing. Both increments
    are nonnegative in the recovered scalar order. -/
theorem edge_gain (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (pa : ro_positive Q e o a)
    (nv : am_mul Q e o n v r) (zv : am_mul Q e o z v t)
    (ht : IntrinsicSum Q h t k) (agk : am_mul Q e o a g k)
    (rg : IntrinsicSum Q r g y) (prev : ap_value Q e o h r b) :
    ∃ m u p d x, ro_real_square Q e o m ∧ ro_real_square Q e o u ∧
      am_mul Q e o z m p ∧ IntrinsicSum Q b p d ∧ IntrinsicSum Q d u x ∧
      ap_value Q e o k y x := by
  obtain ⟨v2,vv,_⟩ := ap_total w v v
  obtain ⟨g2,gg,_⟩ := ap_total w g g
  obtain ⟨m,nm,_⟩ := am_total w (ad_axis w nv) v2
  obtain ⟨u,au,_⟩ := am_total w (ad_axis w agk) g2
  obtain ⟨p,zp,_⟩ := am_total w (ad_axis w zv) m
  have vr := aq_second w vv (ro_self w pn.1) nv nm
  have tr := ap_linear w vr zv zp
  have kg := ap_linear w gg agk au
  obtain ⟨d,bp⟩ := (an_group w).reversible.toProbeSum.total b p
  obtain ⟨x,du⟩ := (an_group w).reversible.toProbeSum.total d u
  exact ⟨m,u,p,d,x,ro_product w pn.1 (ro_diag w vv) nm,
    ro_product w pa.1 (ro_diag w gg) au,zp,bp,du,
    ah_add_right w (ap_add w prev tr ht bp) kg rg du⟩

variable {m u p d x : X}

/-- The same balance can be propagated along different edge relations. -/
def Energy (Q : X → X → Prop) (e o z r h : X) : Prop :=
  ∃ mass work prod b, ro_real_square Q e o mass ∧ ro_positive Q e o work ∧
    am_mul Q e o z mass prod ∧ IntrinsicSum Q work prod b ∧ ap_value Q e o h r b

theorem energy_add (w : rw_marked Q e o f M D P) (rz : Aligned Q e z)
    (before : Energy Q e o z r h)
    (gain : ∀ b, ap_value Q e o h r b →
      ∃ l u q d x, ro_real_square Q e o l ∧ ro_real_square Q e o u ∧
        am_mul Q e o z l q ∧ IntrinsicSum Q b q d ∧ IntrinsicSum Q d u x ∧
        ap_value Q e o k y x) : Energy Q e o z y k := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,a,p,b,pm,pa,zp,ab,hb⟩ := before
  obtain ⟨l,u,q,d,x,pl,pu,zq,bq,du,kx⟩ := gain b hb
  obtain ⟨M',ml⟩ := plus m l
  obtain ⟨A,au⟩ := plus a u
  obtain ⟨B,pq⟩ := plus p q
  obtain ⟨Z,MZ,_⟩ := am_total w rz M'
  have ZB := (an_group w).single (ag_distrib w ml zp zq MZ) pq
  obtain ⟨j',qu⟩ := plus q u
  have bx := raq_medial w bq (zero u).1 (zero b).2 qu du
  exact ⟨M',A,B,x,ro_add w pm pl ml,ro_rise w pu pa (an_swap w au),
    am_move w MZ am_refl am_refl ZB,raq_medial w ab (an_swap w qu) au pq bx,kx⟩

/-- At a zero exterior value, work + z·mass = 0. Positive work
    rules out zero mass and every real square z. Conjugating the
    same identity then cancelling the mass forces z to be real. -/
theorem energy_close (w : rw_marked Q e o f M D P) (rz : Aligned Q e z)
    (bal : Energy Q e o z r h) (closed : SameRow Q r o) :
    am_star Q e o z z ∧ ¬ ro_real_square Q e o z := by
  obtain ⟨m,a,p,b,pm,pa,zp,ab,hb⟩ := bal
  have ho := ap_compat w hb am_refl closed am_refl
  have bo := (aq_star_zero w (aq_star w ho (ap_zero w h))).mp am_refl
  have balance := (ag_rows w am_refl am_refl bo).mp ab
  have no : ¬ ro_real_square Q e o p :=
    fun sq => pa.2 (ro_proper w pa.1 sq balance).1
  have mn : ¬ SameRow Q m o := by
    intro mz
    have pz := (am_zero w zp).mpr (.inr mz)
    exact no (ro_transport w ro_zero (am_rev pz))
  have real := ro_difference w (ro_self w pa.1) am_star_zero balance
  obtain ⟨z',az',zz',_,_⟩ := am_star_total w rz
  obtain ⟨p',zp',_⟩ := am_total w az' m
  have rm := am_star_axis w (ro_self w pm)
  have pp := am_star_congr w (ac_star_product w zz' (ro_self w pm) zp zp') real am_refl
  have same := (am_cancel w mn (ah_reverse w rm zp') (ah_reverse w rm zp)).mpr pp
  exact ⟨am_star_move w zz' am_refl same,fun sq => no (ro_product w sq pm zp)⟩

/-- The boundary pairing equals a positive energy plus z times a
    nonnegative mass. Both witnesses are constructed, with the energy
    initialized to two before any step. -/
theorem prefix_energy (w : rw_marked Q e o f M D P) (rz : Aligned Q e z)
    (path : Prefix Q e o z n r h) :
    ro_positive Q e o n ∧
    ∃ mass work prod b, ro_real_square Q e o mass ∧ ro_positive Q e o work ∧
      am_mul Q e o z mass prod ∧ IntrinsicSum Q work prod b ∧ ap_value Q e o h r b := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine path (fun i x l => ro_positive Q e o i ∧
    ∃ mass work prod b, ro_real_square Q e o mass ∧ ro_positive Q e o work ∧
      am_mul Q e o z mass prod ∧ IntrinsicSum Q work prod b ∧ ap_value Q e o l x b) ?_ ?_
  · intro b ee
    have pb := ro_rise w (ro_unit w).1 (ro_unit w) ee
    exact ⟨ro_unit w,o,b,o,b,ro_zero,pb,am_zero_right w rz,(zero b).2,
      ap_scalar w (an_sum_axis w am_unit am_unit ee)⟩
  rintro i r h j y k ⟨pi,bal⟩ ⟨ij,c,v,t,g,jc,nv,zv,ht,cg,rg⟩
  have pj := ro_rise w pi.1 (ro_unit w) ij
  have pc := ro_rise w pj.1 (ro_unit w) jc
  exact ⟨pj,energy_add w rz bal (fun _ => edge_gain w pi pc nv zv ht cg rg)⟩

theorem boundary_energy (w : rw_marked Q e o f M D P) (rz : Aligned Q e z)
    (path : Prefix Q e o z n r h) (closed : SameRow Q r o) :
    am_star Q e o z z ∧ ¬ ro_real_square Q e o z := by
  exact energy_close w rz (prefix_energy w rz path).2 closed

#print axioms energy_add
#print axioms energy_close
#print axioms edge_gain
#print axioms prefix_energy
#print axioms boundary_energy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
