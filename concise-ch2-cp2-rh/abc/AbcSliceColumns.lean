import AbcOutputLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c j m A B T R H V W : X}

/-- For any two positive counts below a common bound c, group them
    separately using their actual radicals. The resulting product s
    satisfies (js)^m ≤ (jAB)^m c² for any upper bounds A,B on the radicals. -/
theorem abc_slice_columns (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (hc : rc_count Q e o c) (ac : Within Q e o a c) (bc : Within Q e o b c)
    (hA : rc_count Q e o A) (hB : rc_count Q e o B)
    (ra : ∀ U, AbcRadical Q e o a U → Within Q e o U A)
    (rb : ∀ U, AbcRadical Q e o b U → Within Q e o U B)
    (AB : am_mul Q e o A B T) (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (jT : am_mul Q e o j T R) (cc : am_mul Q e o c c H)
    (Rm : rpow_at Q e o R m V) (VH : am_mul Q e o V H W) :
    ∃ i t s S U, AbcGroups Q e o m a i ∧ AbcGroups Q e o m b t ∧
      am_mul Q e o i t s ∧ am_mul Q e o j s S ∧ rc_count Q e o S ∧
      (¬ SameRow Q S o) ∧ rpow_at Q e o S m U ∧ Within Q e o U W := by
  obtain ⟨l,hl,lm⟩ := (rc_cases hm).resolve_left nm
  obtain ⟨E,ae⟩ := abc_radical_exists w ha na
  obtain ⟨F,bf⟩ := abc_radical_exists w hb nb
  obtain ⟨i,_,gi,ci⟩ := abc_group_cost w ha na hl lm ae
  obtain ⟨t,_,gt,ct⟩ := abc_group_cost w hb nb hl lm bf
  obtain ⟨s,hs,it⟩ := cd_mul w ci.1 ct.1
  obtain ⟨S,hS,js⟩ := cd_mul w hj hs
  obtain ⟨p,hp,ab⟩ := cd_mul w ha hb
  obtain ⟨C,hC,EF⟩ := cd_mul w ae.1 bf.1
  obtain ⟨_,ns,x,y,z,sx,Cy,yp,_,xz⟩ := abc_join_cost w ab EF it ci ct
  have nS := aq_live w js nj ns
  obtain ⟨U,Sm,_⟩ := abc_power w hS nS hm
  refine ⟨i,t,s,S,U,gi,gt,it,js,hS,nS,Sm,?_⟩
  have nC := aq_live w EF ((abc_radical_iff w ha na).mp ae).2.1
    ((abc_radical_iff w hb nb).mp bf).2.1
  have nz := aq_live w yp (abc_power_live w hC nC Cy) (aq_live w ab na nb)
  have xz' := divisor_within w (abc_power_count w hs sx) nz xz
  have hy := abc_power_count w hC Cy
  obtain ⟨J,jm,hJ,_⟩ := abc_power w hj nj hm
  obtain ⟨L,hL,Jy⟩ := cd_mul w hJ hy
  obtain ⟨d,_,Jz⟩ := cd_mul w hJ (count_mul w hy hp yp)
  have Ud := abc_mul_mono w hJ (count_mul w hy hp yp) (abc_within_self w J) xz'
    ((rpow_product w js jm sx).mp Sm) Jz
  have hT := count_mul w hA hB AB
  have CT := abc_mul_mono w ae.1 hB (ra E ae) (rb F bf) EF AB
  obtain ⟨K,hK,jC⟩ := cd_mul w hj hC
  have KR := abc_mul_mono w hj hT (abc_within_self w j) CT jC jT
  have LV := abc_power_mono w hK (count_mul w hj hT jT) KR
    ((rpow_product w jC jm Cy).mpr Jy) Rm
  have pH := abc_mul_mono w ha hc ac bc ab cc
  exact within_trans w Ud (abc_mul_mono w hL (count_mul w hc hc cc)
    LV pH (am_compose w Jy yp Jz) VH)

#print axioms abc_slice_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
