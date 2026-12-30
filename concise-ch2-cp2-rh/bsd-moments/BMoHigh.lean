import BMoPow

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The signed reading at i is positive and its k-th power exceeds
    c times i^b. We use b = (k-1)+k. The index also satisfies r i ≤ n. -/
def BMoHigh (Q : X → X → Prop) (e o : X) (F : X → X → Prop)
    (r n j c k b : X) : Prop :=
  ∃ i a v y u p z, rc_count Q e o i ∧ ¬ SameRow Q i o ∧ am_mul Q e o r i a ∧
    Within Q e o a n ∧ BOTotal Q e o F i v ∧ am_mul Q e o j v y ∧
    rc_count Q e o y ∧ rpow_at Q e o y k u ∧ rpow_at Q e o i b p ∧
    am_mul Q e o c p z ∧ Smaller Q e o z u

/-- A nonnegative upper bound on a signed input with a prescribed
    budget for its k-th power. Negative inputs can use zero. -/
def BMoCap (Q : X → X → Prop) (e o k x a : X) : Prop :=
  ∃ y u, rc_count Q e o y ∧ Within Q e o x y ∧ rpow_at Q e o y k u ∧ Within Q e o u a

theorem bmo_zero (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k) :
    rpow_at Q e o o k o := by
  obtain ⟨u,ou,_⟩ := bmo_pow w (rc_null am_refl) hl
  exact rpow_succ ou lk am_zero_left

theorem bmo_endpoint (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hj : Whole Q e o j) (hc : rc_count Q e o c)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k) (hb : rc_count Q e o b)
    (hi : rc_count Q e o i) (hq : rc_count Q e o q) (iq : Within Q e o i q)
    (ri : am_mul Q e o r i a) (an' : Within Q e o a n)
    (read : BOTotal Q e o F i v) (jv : am_mul Q e o j v x)
    (qp : rpow_at Q e o q b p) (cp : am_mul Q e o c p z) :
    BMoHigh Q e o F r n j c k b ∨ BMoCap Q e o k x z := by
  have hz := count_mul w hc (bmo_count w hq qp) cp
  have blank : Within Q e o x o → BMoCap Q e o k x z :=
    fun small => ⟨o,o,rc_null am_refl,small,bmo_zero w hl lk,
      z,hz,((an_group w).reversible.toProbeSum.zero (ra_origin w) z).1⟩
  rcases hs_row_cases w i o with io|ni
  · have xo := (am_zero w jv).mpr (.inr (bk_empty w io read))
    exact .inr (blank ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xo⟩)
  rcases whole_mul w hj (bo_signed w (bo_sum_data w data) read) jv with hx|⟨d,hd,dx⟩
  · obtain ⟨u,xu,hu⟩ := bmo_pow w hx (rc_succ hl lk)
    obtain ⟨t,it,ht⟩ := bmo_pow w hi hb
    obtain ⟨s,hs,ct⟩ := cd_mul w hc ht
    rcases bds_bound w (.inl hu) hs with high|us
    · exact .inl ⟨i,a,v,x,u,t,s,hi,ni,ri,an',read,jv,hx,xu,it,ct,high⟩
    exact .inr ⟨x,u,hx,bo_inside w,xu,within_trans w us
      (be_mono w hc (bmo_mono w hi hq iq it qp) ct cp)⟩
  exact .inr (blank ⟨d,hd,an_swap w dx⟩)

/-- Both interpolation endpoints can use the larger of two caps. -/
theorem bmo_max (w : rw_marked Q e o f M D P) (left : BMoCap Q e o k x z)
    (right : BMoCap Q e o k y z) :
    ∃ a u, rc_count Q e o a ∧ Within Q e o x a ∧ Within Q e o y a ∧
      rpow_at Q e o a k u ∧ Within Q e o u z := by
  obtain ⟨a,u,ha,xa,au,uz⟩ := left
  obtain ⟨b,v,hb,yb,bv,vz⟩ := right
  obtain ⟨d,hd,ad|bd⟩ := rc_distance w ha hb
  · exact ⟨b,v,hb,within_trans w xa ⟨d,hd,ad⟩,yb,bv,vz⟩
  exact ⟨a,u,ha,xa,within_trans w yb ⟨d,hd,bd⟩,au,uz⟩

#print axioms BMoHigh
#print axioms BMoCap
#print axioms bmo_zero
#print axioms bmo_endpoint
#print axioms bmo_max
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
