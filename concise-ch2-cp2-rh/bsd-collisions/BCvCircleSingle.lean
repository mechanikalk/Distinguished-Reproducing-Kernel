import BCvCircleRay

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


/-- Two further hits of the circle on a line through the reference hit coincide.
    The representative of the slope and the intercept are shared in
    all three evaluations of the quadratic. -/
theorem bcv_circle_single (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ne : ¬ BVNull Q e o p E)
    (two : IntrinsicSum Q e e a) (odd : ¬ CountDvd Q e o p a)
    (hc : rc_count Q e o c) (hd : rc_count Q e o d) (cp : Smaller Q e o c p)
    (origin : BCvCircle Q e o E p c d)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xp : Smaller Q e o x p) (yp : Smaller Q e o y p)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (up : Smaller Q e o u p) (vp : Smaller Q e o v p)
    (left : BCvCircle Q e o E p x y) (right : BCvCircle Q e o E p u v)
    (cx : ¬ SameRow Q c x) (cu : ¬ SameRow Q c u)
    (first : BCvSlope Q e o p c d x y s) (second : BCvSlope Q e o p c d u v s) :
    SameRow Q x u ∧ SameRow Q y v := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hs := first.1
  obtain ⟨k,hk,sc⟩ := cd_mul w hs hc
  obtain ⟨t,kt⟩ := grp.reversible.onto k d
  have ht := bpo_diff w (.inl hd) (.inl hk) (an_swap w kt)
  obtain ⟨r,hr,sx⟩ := cd_mul w hs hx
  obtain ⟨q,rt⟩ := plus r t
  have yq := bcv_slope_line w hp hc hx first sc kt sx rt
  rcases hs_row_cases w x u with xu|diff
  · obtain ⟨g,qy,ng⟩ := yq
    obtain ⟨l,qv,nl⟩ := bcv_slope_line w hp hc hu second sc kt
      (am_move w sx am_refl xu am_refl) rt
    obtain ⟨j,gj⟩ := grp.reversible.onto g l
    exact ⟨xu,bv_unique w hp hy hv yp vp
      ⟨j,defect_assoc w qy gj qv,bv_null_diff w hp ng nl gj⟩ (bv_equal w hp am_refl)⟩
  obtain ⟨r₁,hr₁,su⟩ := cd_mul w hs hu
  obtain ⟨q₁,r₁t⟩ := plus r₁ t
  have vq := bcv_slope_line w hp hc hu second sc kt su r₁t
  obtain ⟨m,hm,ss⟩ := cd_mul w hs hs
  obtain ⟨l,sl⟩ := plus s s
  obtain ⟨j,me⟩ := plus m e
  obtain ⟨B,lt,_⟩ := am_total w (cd_axis w (count_add w hs hs sl)) t
  obtain ⟨J,tt,_⟩ := am_total w (am_star_axis w (whole_real w ht)) t
  obtain ⟨n,en'⟩ := grp.reversible.onto E J
  have hc' := bcv_circle_ray w hp origin (bv_equal w hp am_refl) (.inl hd) sc kt ss me sl lt tt en'
  have hx' := bcv_circle_ray w hp left yq (whole_add w (.inl hr) ht rt) sx rt ss me sl lt tt en'
  have hu' := bcv_circle_ray w hp right vq (whole_add w (.inl hr₁) ht r₁t) su r₁t ss me sl lt tt en'
  have hB := whole_mul w (.inl (count_add w hs hs sl)) ht lt
  have all := bcv_ray_three w hp (.inl (rc_succ hm me)) hB hc hx hu cp xp up hc' hx' hu' cx cu diff
  exact (bcv_circle_live w hp ne two odd hs ht ss me sl lt tt en' all).elim

#print axioms bcv_circle_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
