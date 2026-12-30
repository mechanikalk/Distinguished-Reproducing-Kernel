import ThermalWeightSign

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

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- At zero amplitude count every original row is itself a
    measured step. The two diagonal entries are D and C. -/
theorem thermal_unweighted (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (row : ShellRow Q e o K L x h t d c j) :
    ∃ q, WeightedStep Q e o K L o e x x q d c j := by
  obtain ⟨ht,hh,_,_⟩ := thermal_coefficients w k' l' row
  obtain ⟨p,px⟩ := (thermal_amplitude w k' row.2.2.1).1
  obtain ⟨pp,_⟩ := (thermal_amplitude w k' row.2.2.1).2 p px
  obtain ⟨q,qt⟩ := row.2.1
  have rp := am_star_axis w (ro_self w pp.1)
  exact ⟨q,h,t,d,c,j,h,t,d,c,j,p,p,e,row,row,px,px,qt,
    rpow_one w (ad_axis w ht),rpow_one w (ad_axis w (am_reverse w ht)),
    rpow_one w (ad_axis w row.2.2.2.1),rpow_one w (am_closed w hh (ad_axis w hh)),
    rpow_one w rp,rpow_zero rp,am_one_left,am_one_left,am_one_left⟩

/-- For a rate k with k + s n = 0, its calibrated coefficient is
    the negative reciprocal of s. -/
theorem thermal_signed_rate (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (ps : ro_positive Q e o s)
    (sn : am_mul Q e o s n m) (mk : IntrinsicSum Q m k o)
    (eu : IntrinsicSum Q e u o) :
    ∃ Y, am_mul Q e o s Y u ∧ am_mul Q e o k Y n ∧
      ∀ y, am_mul Q e o k y n ↔ SameRow Q y Y := by
  have rn := am_star_axis w (ro_self w pn.1)
  have rk := az_diff_axis w (am_closed w sn rn) (am_null w) mk
  have nk : ¬ SameRow Q k o := fun zero => (ro_times w ps pn sn).2 ((rc_add_zero w zero).mp mk)
  obtain ⟨Y,ys⟩ := ap_divide w (ad_axis w sn) (az_diff_axis w am_unit (am_null w) eu) ps.2
  have sy := aq_comm w ys (ad_axis w sn)
  obtain ⟨z,nu,_⟩ := am_total w rn u
  have my := am_compose w (aq_comm w sn rn) sy nu
  have nz := ag_distrib w eu (am_one_right w rn) nu (am_zero_right w rn)
  obtain ⟨c,kc,_⟩ := am_total w rk Y
  have cn := (an_group w).cancel (ad_right w (an_group w) mk my kc am_zero_left)
    (an_swap w nz) am_refl
  have ky := am_move w kc am_refl am_refl cn
  exact ⟨Y,sy,ky,fun _ => ⟨fun prod => (am_cancel w nk prod ky).mpr am_refl,
    fun eq => am_move w ky am_refl (am_rev eq) am_refl⟩⟩

/-- The same width comparison at zero amplitude count selects
    signed coefficients. No finite positive total is assumed. -/
theorem thermal_raw_pair (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ r s j m i k l u Y B, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
      SameRow Q i o ∧ IntrinsicSum Q r r j ∧ IntrinsicSum Q j r m ∧
      WidthUnits Q e o e r r ∧ WidthLoss Q e o e i m k ∧ WidthLoss Q e o e i j l ∧
      IntrinsicSum Q k r l ∧ am_mul Q e o k Y r ∧ am_mul Q e o l B r ∧
      IntrinsicSum Q e u o ∧ am_mul Q e o s Y u ∧ am_mul Q e o r B u ∧
      (∀ y b, (∀ x z q R S V, WeightedStep Q e o K L o e x z q R S V →
        WidthMatch Q e o k l r y b R S V) ↔ SameRow Q y Y ∧ SameRow Q b B) := by
  have one := count_one w
  have zero := rpow_count (rpow_zero (o:=o) (am_unit (Q:=Q) (e:=e)))
  obtain ⟨a,s,r,j,m,i,k,l,ea,as',er,rr,jr,si,sr,wr,pr,wk,wl,_,_,_,mk,jl,kr,_⟩ :=
    thermal_rates w zero one (am_one_live w)
  have rs := (ag_rows w ((an_group w).single ea er) am_refl am_refl).mp as'
  have ps := ro_rise w pr.1 (ro_unit w) rs
  obtain ⟨v,rv,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) r
  have rj := am_move w rv am_refl am_refl ((an_group w).single
    (ad_right w (an_group w) er am_one_left am_one_left rv) rr)
  have io := (am_zero w si).mpr (.inr am_refl)
  obtain ⟨u,eu⟩ := (an_group w).reversible.onto e o
  obtain ⟨Y,sy,ky,uy⟩ := thermal_signed_rate w pr ps sr ((ag_rows w am_refl am_refl io).mp mk) eu
  obtain ⟨B,rb,lb,ub⟩ := thermal_signed_rate w pr pr rj ((ag_rows w am_refl am_refl io).mp jl) eu
  obtain ⟨_,_,_,_,_,_,_,_,tests⟩ := thermal_all_tests w k' l' zero one (am_one_live w) k l r
  refine ⟨r,s,j,m,i,k,l,u,Y,B,er,rs,io,rr,jr,wr,wk,wl,kr,ky,lb,eu,sy,rb,?_⟩
  intro y b
  exact (tests y b).2.trans ⟨fun pair => ⟨(uy y).mp pair.1,(ub b).mp pair.2⟩,
    fun eq => ⟨(uy y).mpr eq.1,(ub b).mpr eq.2⟩⟩

/-- A negative coefficient times the signed loss gives a positive
    multiple of the increase of the diagonal. -/
theorem thermal_raw_mode (w : rw_marked Q e o f M D P)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u)
    (ry : am_mul Q e o R Y y) (yi : IntrinsicSum Q y I Y) :
    ∃ p, am_mul Q e o s I p ∧ IntrinsicSum Q e p R := by
  obtain ⟨p,si,_⟩ := am_total w (ad_axis w sy) I
  obtain ⟨v,ru,_⟩ := am_total w (ad_axis w ry) u
  have sv := raq_cross w ry sy ru
  have rv := ag_distrib w eu (am_one_right w (ad_axis w ry)) ru (am_zero_right w (ad_axis w ry))
  exact ⟨p,si,az_difference w (an_swap w eu) (an_swap w rv) (ag_distrib w yi sv si sy)⟩

#print axioms thermal_unweighted
#print axioms thermal_signed_rate
#print axioms thermal_raw_pair
#print axioms thermal_raw_mode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
