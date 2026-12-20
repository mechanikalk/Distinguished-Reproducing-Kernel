import AbcOutputEntry
import AbcOutputCost
import AbcOutputBudget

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

variable {A B C E R S T U V W Y Z D' : X}

/-- For the same entry choose two descriptions of the original
    summands. Their second products, together with the label, satisfy
    (jst)^m ≤ Y^v for m = (k+1)D' and v = kD'+2. -/
theorem abc_output_columns (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l) (two : IntrinsicSum Q e e d)
    (hD : rc_count Q e o D') (dD : Within Q e o d D')
    (lD : am_mul Q e o l D' m) (kD : am_mul Q e o k D' p) (pd : IntrinsicSum Q p d v)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hY : rc_count Q e o Y)
    (hit : AbcOutputEntry Q e o k l Y a b j) :
    ∃ i t s S U Z, AbcGroups Q e o m a i ∧ AbcGroups Q e o m b t ∧
      am_mul Q e o i t s ∧ am_mul Q e o j s S ∧ rc_count Q e o S ∧ (¬ SameRow Q S o) ∧
      rpow_at Q e o S m U ∧ rpow_at Q e o Y v Z ∧ Within Q e o U Z := by
  obtain ⟨hj,nj,c,n,r,z,J,u,bv,point,⟨hz,E,rc,Ez⟩,zY,jr,jl,ck,ex⟩ := hit
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  have nE : ¬ SameRow Q E o := fun eo => nc ((am_zero w Ez).mpr (.inl eo))
  have nz : ¬ SameRow Q z o := fun zo => nc ((am_zero w Ez).mpr (.inr zo))
  have ha := point.1
  have hb := point.2.1
  have na := point.2.2.1
  have nb := point.2.2.2.1
  obtain ⟨A,ra⟩ := abc_radical_exists w ha na
  obtain ⟨B,rb⟩ := abc_radical_exists w hb nb
  obtain ⟨T,AB,TE⟩ := abc_split_radical w point ra rb rc
  have hT := count_mul w ra.1 rb.1 AB
  have nT : ¬ SameRow Q T o := fun To =>
    (abc_positive w point).2.2.2.2.2.1 ((am_zero w TE).mpr (.inl To))
  obtain ⟨R,hR,jT⟩ := cd_mul w hj hT
  have nR := aq_live w jT nj nT
  obtain ⟨x,Rl,hx,_⟩ := abc_power w hR nR (rpow_count jl)
  obtain ⟨y,zk,_⟩ := abc_power w hz nz (rpow_count ck)
  obtain ⟨g,_,xE⟩ := cd_mul w hx rc.1
  have gy := (abc_output_cancel w hR rc.1 nE hz (am_compose w jT TE jr) Ez kl jl ck Rl zk xE).mp ex
  obtain ⟨M,hM,Mm⟩ := (rc_cases hm).resolve_left nm
  obtain ⟨i,_,gi,ci⟩ := abc_group_cost w ha na hM Mm ra
  obtain ⟨t,_,gt,ct⟩ := abc_group_cost w hb nb hM Mm rb
  obtain ⟨s,hs,it⟩ := cd_mul w ci.1 ct.1
  obtain ⟨S,hS,js⟩ := cd_mul w hj hs
  obtain ⟨N,_,ab⟩ := cd_mul w ha hb
  obtain ⟨H,hH,cc⟩ := cd_mul w hc hc
  obtain ⟨U,_,Sm,_⟩ := rpow_total w (cd_axis w hS) hm
  obtain ⟨V,Rm,hV,_⟩ := abc_power w hR nR hm
  obtain ⟨W,_,VH⟩ := cd_mul w hV hH
  have UW := abc_output_cost w point hT nT ab (abc_join_cost w ab AB it ci ct) hj nj jT js cc Sm Rm VH
  have hv := count_add w (count_mul w (rpow_count ck) hD kD) (rc_succ (count_one w) two) pd
  obtain ⟨P',zv,_⟩ := abc_power w hz nz hv
  obtain ⟨Z,_,Yv,_⟩ := rpow_total w (cd_axis w hY) hv
  have WP := abc_output_budget w hR rc.1 nE hz Ez Rl zk xE gy two hD dD lD kD pd cc Rm VH zv
  exact ⟨i,t,s,S,U,Z,gi,gt,it,js,hS,aq_live w js nj (aq_live w it ci.2.1 ct.2.1),Sm,Yv,
    within_trans w UW (within_trans w WP (abc_power_mono w hz hY zY zv Yv))⟩

#print axioms abc_output_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
