import BCvRayLine
import BCvSlope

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


/-- Two further hits on one line through the reference hit coincide.
    The representative of the slope and the intercept are shared in
    all three evaluations of the quadratic. -/
theorem bcv_slope_single (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (na : ¬ BVNull Q e o p A)
    (two : IntrinsicSum Q e e a) (three : IntrinsicSum Q a e b)
    (good : ¬ CountDvd Q e o p b)
    (hc : rc_count Q e o c) (hd : rc_count Q e o d) (cp : Smaller Q e o c p)
    (origin : BCvPair Q e o A p c d)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xp : Smaller Q e o x p) (yp : Smaller Q e o y p)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (up : Smaller Q e o u p) (vp : Smaller Q e o v p)
    (left : BCvPair Q e o A p x y) (right : BCvPair Q e o A p u v)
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
  rcases hs_row_cases w x u with xu|ne
  · obtain ⟨g,qy,ng⟩ := yq
    obtain ⟨l,qv,nl⟩ := bcv_slope_line w hp hc hu second sc kt
      (am_move w sx am_refl xu am_refl) rt
    obtain ⟨j,gj⟩ := grp.reversible.onto g l
    exact ⟨xu,bv_unique w hp hy hv yp vp
      ⟨j,defect_assoc w qy gj qv,bv_null_diff w hp ng nl gj⟩ (bv_equal w hp am_refl)⟩
  obtain ⟨r₁,hr₁,su⟩ := cd_mul w hs hu
  obtain ⟨q₁,r₁t⟩ := plus r₁ t
  have vq := bcv_slope_line w hp hc hu second sc kt su r₁t
  have xq := bcv_ray_pair w hp hx (whole_add w (.inl hr) ht rt) left yq
  have uq := bcv_ray_pair w hp hu (whole_add w (.inl hr₁) ht r₁t) right vq
  obtain ⟨i,se⟩ := plus s e
  have hi := rc_succ hs se
  obtain ⟨l,si⟩ := plus s i
  obtain ⟨m,hm,prod⟩ := cd_mul w hs hi
  obtain ⟨j,me⟩ := plus m e
  obtain ⟨B,lt,_⟩ := am_total w (cd_axis w (count_add w hs hi si)) t
  obtain ⟨J,tt,_⟩ := am_total w (am_star_axis w (whole_real w ht)) t
  obtain ⟨n,ja⟩ := plus J A
  have hc' := bcv_ray_line w origin sc kt se si prod me lt tt ja
  have hx' := bcv_ray_line w xq sx rt se si prod me lt tt ja
  have hu' := bcv_ray_line w uq su r₁t se si prod me lt tt ja
  have hB := whole_mul w (.inl (count_add w hs hi si)) ht lt
  have all := bcv_ray_three w hp (.inl (rc_succ hm me)) hB hc hx hu cp xp up hc' hx' hu' cx cu ne
  exact (bcv_ray_nonzero w hp na two three good hs ht se si prod me lt tt ja all).elim

#print axioms bcv_slope_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
