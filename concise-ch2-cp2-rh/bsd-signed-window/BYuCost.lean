import BYtModel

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Write n = 2 s y and m = 2 n. Then l = 8 s k + 1 gives the
    exact margin n y between n (l y) and k m². -/
theorem byu_cost (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e p)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (hk : rc_count Q e o k) (sp : am_mul Q e o s p a)
    (pa : am_mul Q e o p a b) (pb : am_mul Q e o p b c)
    (ck : am_mul Q e o c k u) (ue : IntrinsicSum Q u e l)
    (yy : IntrinsicSum Q y y r) (sr : am_mul Q e o s r n)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (step : IntrinsicSum Q n n m) (mm : am_mul Q e o m m t)
    (ly : am_mul Q e o l y v) (nv : am_mul Q e o n v z)
    (kt : am_mul Q e o k t x) :
    ∃ j, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ am_mul Q e o n y j ∧ IntrinsicSum Q x j z := by
  have hp := rc_succ (count_one w) two
  have ay := am_compose w sp ((ri_double w two).mpr yy) sr
  have pm := (ri_double w two).mpr step
  have bm := am_compose w pa ay pm
  obtain ⟨q,hq,pq⟩ := cd_mul w hp (count_add w hn hn step)
  have cy := am_compose w pb bm pq
  have nq := bhc_assoc w (aq_comm w pm (cd_axis w hn)) pq mm
  obtain ⟨d,_,kq⟩ := cd_mul w hk hq
  have uy := am_compose w (aq_comm w ck (cd_axis w hk)) cy kq
  have uv := ad_right w (an_group w) ue uy am_one_left ly
  obtain ⟨j,hj,nj⟩ := cd_mul w hn hy
  exact ⟨j,hj,aq_live w nj nn ny,nj,ag_distrib w uv (packet_commute w kq nq kt) nj nv⟩

#print axioms byu_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
