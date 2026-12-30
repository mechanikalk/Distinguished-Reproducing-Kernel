import BRvReverse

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

/-- The forward scaling implication also holds for zero. -/
theorem brv_scale (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o H) (ha : Whole Q e o a)
    (scale : ∀ q x y, rc_count Q e o q → ¬ SameRow Q q o →
      F q x → H q y → am_mul Q e o a x y)
    (thin : BOThin Q e o F) : BOThin Q e o H := by
  rcases hs_row_cases w a o with ao|na
  · intro m hm _
    refine ⟨o,rc_null am_refl,?_⟩
    intro n v y s hn nn _ obs mv sq
    obtain ⟨u,read⟩ := (bo_sum_data w (bo_sum_data w src)).1 n hn nn
    have av := bsl_total w out (am_star_axis w (whole_real w ha)) scale read obs
    have vo := am_congr w av am_zero_left ao am_refl
    exact ⟨o,rc_null am_refl,⟨s,count_mul w hn hn sq,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) s).1⟩,
      .inl (am_congr w mv (am_zero_right w (cd_axis w hm)) am_refl vo)⟩
  exact (bsl_scale w src out ha na scale).mpr thin

/-- Compare against every signed multiple. A disagreement at d prevents
    even a weak ordering at all endpoints. -/
theorem brv_cross (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G)
    (thin : BOThin Q e o F) (next : BOThin Q e o (BODiv Q e o F))
    (zero : BCnZero Q e o G) (ha : Whole Q e o a)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dx : BOTotal Q e o F d x) (dy : BOTotal Q e o G d y)
    (ax : am_mul Q e o a x z) (ne : ¬ SameRow Q z y) :
    ∃ n u v b, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ BOTotal Q e o F n u ∧
      BOTotal Q e o G n v ∧ am_mul Q e o a u b ∧ Smaller Q e o v b := by
  let H := fun n b => ∃ u, F n u ∧ am_mul Q e o a u b
  have ra := am_star_axis w (whole_real w ha)
  have data : BOData Q e o H := by
    refine ⟨?_,?_,?_⟩
    · intro n hn nn
      obtain ⟨u,nu⟩ := src.1 n hn nn
      obtain ⟨v,au,_⟩ := am_total w ra u
      exact ⟨v,u,nu,au⟩
    · rintro n v hn nn ⟨u,nu,au⟩
      exact whole_mul w ha (src.2.1 n u hn nn nu) au
    rintro n m u v hn nn nm ⟨p,np,ap⟩ ⟨q,mq,aq⟩
    exact am_congr w ap aq am_refl (src.2.2 n m p q hn nn nm np mq)
  have scale : ∀ n u v, rc_count Q e o n → ¬ SameRow Q n o →
      F n u → H n v → am_mul Q e o a u v := by
    rintro n u v hn nn nu ⟨p,np,ap⟩
    exact am_move w ap am_refl (src.2.2 n n p u hn nn am_refl np nu) am_refl
  have first := bcn_adjacent w data (brv_scale w src data ha scale thin)
    (brv_scale w (bo_repeat_data w src) (bo_repeat_data w data) ha
      (fun _ _ _ hn nn => bsl_pass w src data ra scale hn nn) next)
  obtain ⟨t,dt⟩ := (bo_sum_data w (bo_sum_data w data)).1 d hd nd
  have zt := am_congr w ax (bsl_total w data ra scale dx dt) am_refl am_refl
  obtain ⟨n,b,v,hn,nn,nb,nv,vb⟩ := brv_reverse w data out first zero hd nd dt dy
    (fun eq => ne (am_trans zt eq))
  obtain ⟨u,nu⟩ := (bo_sum_data w (bo_sum_data w src)).1 n hn nn
  exact ⟨n,u,v,b,hn,nn,nu,nv,bsl_total w data ra scale nu nb,vb⟩

#print axioms brv_scale
#print axioms brv_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
