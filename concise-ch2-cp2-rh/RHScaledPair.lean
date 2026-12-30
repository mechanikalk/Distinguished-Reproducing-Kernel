import RHMatrixSquare
import RHNormScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f r u h v g a b x y p q d m i j : X}

/-- Both outputs of the column action use the same scale. -/
def ScaledPair (Q : X → X → Prop) (e o r u h v g a b x y : X) : Prop :=
  ∃ i j, MatrixPair Q e o u h v g a b i j ∧ am_mul Q e o r i x ∧ am_mul Q e o r j y

theorem scaled_total (w : rw_marked Q e o f M D P) (rr : Aligned Q e r)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (u h v g : X) :
    ∃ x y, ScaledPair Q e o r u h v g a b x y := by
  obtain ⟨i,j,action⟩ := matrix_total w ra rb u h v g
  obtain ⟨x,ri,_⟩ := am_total w rr i
  obtain ⟨y,rj,_⟩ := am_total w rr j
  exact ⟨x,y,i,j,action,ri,rj⟩

theorem scaled_axes (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (rv : Aligned Q e v) (rg : Aligned Q e g)
    (step : ScaledPair Q e o r u h v g a b x y) : Aligned Q e x ∧ Aligned Q e y := by
  obtain ⟨_,_,action,ri,rj⟩ := step
  obtain ⟨si,sj⟩ := matrix_axes w ru rh rv rg action
  exact ⟨am_closed w ri si,am_closed w rj sj⟩

theorem scaled_single (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (rv : Aligned Q e v) (rg : Aligned Q e g)
    (one : ScaledPair Q e o r u h v g a b x y)
    (other : ScaledPair Q e o r u h v g a b p q) : x = p ∧ y = q := by
  obtain ⟨rp,rq⟩ := scaled_axes w ru rh rv rg other
  obtain ⟨_,_,left,ri,rj⟩ := one
  obtain ⟨k,l,right,rk,rl⟩ := other
  obtain ⟨ik,jl⟩ := matrix_single w pin ru rh rv rg left right
  subst k
  subst l
  exact ⟨pin (rw_exact pin rp) (am_congr w ri rk am_refl am_refl),
    pin (rw_exact pin rq) (am_congr w rj rl am_refl am_refl)⟩

/-- Move a common scale from a row value to its two coefficients. -/
theorem combine_scale (w : rw_marked Q e o f M D P)
    (row : Combination Q e o i j u v a) (ri : am_mul Q e o r i x)
    (rj : am_mul Q e o r j y) (ra : am_mul Q e o r a p) :
    Combination Q e o x y u v p := by
  obtain ⟨s,t,iu,jv,sum⟩ := row
  obtain ⟨_,rs,_⟩ := am_total w (ad_axis w ri) s
  obtain ⟨_,rt,_⟩ := am_total w (ad_axis w ri) t
  exact ⟨_,_,am_compose w ri iu rs,am_compose w rj jv rt,ag_distrib w sum rs rt ra⟩

/-- When the scale squared times the oriented area is the unit, two
    successive trace-zero actions negate both input coordinates. -/
theorem scaled_square (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (rv : Aligned Q e v) (rg : Aligned Q e g)
    (diag : IntrinsicSum Q u g o) (area : Area Q e o u h v g d)
    (rr : am_mul Q e o r r m) (md : am_mul Q e o m d e)
    (first : ScaledPair Q e o r u h v g a b x y)
    (second : ScaledPair Q e o r u h v g x y p q) :
    IntrinsicSum Q a p o ∧ IntrinsicSum Q b q o := by
  obtain ⟨_,_,left,ri,rj⟩ := first
  obtain ⟨k,l,right,rk,rl⟩ := second
  obtain ⟨t,neg,_⟩ := (an_group w).inverse d
  have rt := az_diff_axis w (ad_axis w (am_reverse w md)) (am_null w) neg
  obtain ⟨A,ta,_⟩ := am_total w rt a
  obtain ⟨B,tb,_⟩ := am_total w rt b
  have square := matrix_square w ru rh rv rg diag area neg left ta tb
  obtain ⟨C,rA,_⟩ := am_total w (ad_axis w rr) A
  obtain ⟨D,rB,_⟩ := am_total w (ad_axis w rr) B
  have moved : MatrixPair Q e o u h v g x y C D :=
    ⟨combine_scale w square.1 ri rj rA,combine_scale w square.2 ri rj rB⟩
  obtain ⟨kc,ld⟩ := matrix_single w pin ru rh rv rg right moved
  subst k
  subst l
  obtain ⟨_,mt,_⟩ := am_total w (ad_axis w md) t
  have inverse := ag_distrib w neg md mt (am_zero_right w (ad_axis w md))
  have ap := am_compose w mt ta (am_compose w rr rA rk)
  have bq := am_compose w mt tb (am_compose w rr rB rl)
  exact ⟨ad_right w (an_group w) inverse am_one_left ap am_zero_left,
    ad_right w (an_group w) inverse am_one_left bq am_zero_left⟩

#print axioms ScaledPair
#print axioms scaled_total
#print axioms scaled_axes
#print axioms scaled_single
#print axioms combine_scale
#print axioms scaled_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
