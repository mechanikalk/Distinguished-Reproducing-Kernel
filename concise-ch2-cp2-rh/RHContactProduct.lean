import RHContactScale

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

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}

variable {R R' R'' : X → X → Prop}

/-- Full mixed transport includes every label on both faces. -/
def MixedTransport (Q R R' : X → X → Prop) (K L : X → X → X → Prop) : Prop :=
  pmv_pair Q R R' ∧ ∀ x y u v, R x u → R' y v →
    (Q x y ↔ Q u v) ∧ (∀ z, K x y z ↔ K u v z) ∧ ∀ z, L x y z ↔ L u v z

theorem pair_survives (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pair : pmv_pair Q R R') : Survives Q R R' := by
  obtain ⟨x,xe⟩ := contact_exists w pin
  obtain ⟨u,xu⟩ := pair.1.1 x
  obtain ⟨v,ev⟩ := pair.2.1.1 e
  exact ⟨x,e,u,v,xe,xu,ev,pair.2.2 xu ev xe⟩

theorem contact_mixed (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (bd : am_star Q e o b d)
    (left : ∀ x y, R x y ↔ am_mul Q e o a x y)
    (right : ∀ x y, R' x y ↔ am_mul Q e o b x y) :
    (Survives Q R R' ↔ am_mul Q e o d a e) ∧
    (Survives Q R R' ↔ MixedTransport Q R R' K L) := by
  have force : Survives Q R R' → am_mul Q e o d a e := by
    rintro ⟨_,_,_,_,xy,xu,yv,uv⟩
    exact contact_force w pin bd ((left _ _).mp xu) ((right _ _).mp yv) xy uv
  have all : am_mul Q e o d a e → MixedTransport Q R R' K L := by
    intro da
    have ra := ad_axis w (am_reverse w da)
    have nb : ¬ SameRow Q b o :=
      fun h => reciprocal_live w da (am_star_congr w bd am_star_zero h)
    have l := scalar_line w ra (reciprocal_live w (am_reverse w da)) left
    have r := scalar_line w (am_star_axis w bd) nb right
    have labels := fun x y u v xu yv =>
      contact_tables w k' l' bd da ((left x u).mp xu) ((right y v).mp yv)
    exact ⟨pmv_of ⟨l,r,fun {x y u v} xu yv => (labels x y u v xu yv).1⟩,labels⟩
  exact ⟨⟨force,fun h => pair_survives w pin (all h).1⟩,
    ⟨fun h => all (force h),fun h => pair_survives w pin h.1⟩⟩

/-- A single contact in the diagonal action is equivalent to the
    simultaneous motion in the datum and to centrality on both tables. -/
theorem contact_diagonal (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ra : Aligned Q e a) (graph : ∀ x y, R x y ↔ am_mul Q e o a x y) :
    (Survives Q R R ↔ pmv_pair Q R R) ∧
    (Survives Q R R ↔ hs_central K R ∧ hs_central L R) := by
  obtain ⟨b,_,ab,_⟩ := am_star_total w ra
  obtain ⟨force,all⟩ := contact_mixed w pin k' l' ab graph graph
  have swap : am_mul Q e o b a e ↔ am_mul Q e o a b e :=
    ⟨am_reverse w,am_reverse w⟩
  exact ⟨⟨fun h => (all.mp h).1,pair_survives w pin⟩,force.trans (swap.trans
    ((unit_central_both w k' l' ab).trans (graph_center w k' l' ra graph)))⟩

/-- Three actions have the same input pair. The three output pairs
    must be incident. The input pair need not be assumed incident. -/
def CommonContact (Q R R' R'' : X → X → Prop) : Prop :=
  ∃ x y, (∃ u v, R x u ∧ R y v ∧ Q u v) ∧
    (∃ u v, R' x u ∧ R' y v ∧ Q u v) ∧ (∃ u v, R'' x u ∧ R'' y v ∧ Q u v)

theorem contact_path (w : rw_marked Q e o f M D P) (ac : am_mul Q e o a c g)
    (cx : am_mul Q e o c x u) (gx : am_mul Q e o g x v) : am_mul Q e o a u v := by
  obtain ⟨j,aj,_⟩ := am_total w (ad_axis w ac) u
  exact am_move w aj am_refl am_refl (am_congr w (am_compose w ac cx aj) gx am_refl am_refl)

/-- The product image lets either single image serve as the original
    contact for the other factor. -/
theorem common_contact_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rc : Aligned Q e c) (ac : am_mul Q e o a c g)
    (left : ∀ x y, R x y ↔ am_mul Q e o a x y)
    (right : ∀ x y, R' x y ↔ am_mul Q e o c x y)
    (both : ∀ x y, R'' x y ↔ am_mul Q e o g x y) :
    CommonContact Q R R' R'' ↔
    (hs_central K R ∧ hs_central L R) ∧ (hs_central K R' ∧ hs_central L R') := by
  have ra := ad_axis w ac
  obtain ⟨pl,cl⟩ := contact_diagonal w pin k' l' ra left
  obtain ⟨pr,cr⟩ := contact_diagonal w pin k' l' rc right
  constructor
  · rintro ⟨x,y,⟨u,v,xu,yv,uv⟩,⟨s,t,xs,yt,st⟩,j,l,xj,yl,jl⟩
    have ca := aq_comm w ac rc
    exact ⟨cl.mp ⟨s,t,j,l,st,(left _ _).mpr (contact_path w ac ((right _ _).mp xs) ((both _ _).mp xj)),
        (left _ _).mpr (contact_path w ac ((right _ _).mp yt) ((both _ _).mp yl)),jl⟩,
      cr.mp ⟨u,v,j,l,uv,(right _ _).mpr (contact_path w ca ((left _ _).mp xu) ((both _ _).mp xj)),
        (right _ _).mpr (contact_path w ca ((left _ _).mp yv) ((both _ _).mp yl)),jl⟩⟩
  rintro ⟨h,h'⟩
  have l := pl.mp (cl.mpr h)
  have r := pr.mp (cr.mpr h')
  obtain ⟨x,xe⟩ := contact_exists w pin
  obtain ⟨u,xu⟩ := l.1.1 x
  obtain ⟨v,ev⟩ := l.1.1 e
  obtain ⟨s,xs⟩ := r.1.1 x
  obtain ⟨t,et⟩ := r.1.1 e
  obtain ⟨j,sj⟩ := l.1.1 s
  obtain ⟨k,tk⟩ := l.1.1 t
  have st := r.2.2 xs et xe
  exact ⟨x,e,⟨u,v,xu,ev,l.2.2 xu ev xe⟩,⟨s,t,xs,et,st⟩,j,k,
    (both _ _).mpr (am_compose w ac ((right _ _).mp xs) ((left _ _).mp sj)),
    (both _ _).mpr (am_compose w ac ((right _ _).mp et) ((left _ _).mp tk)),l.2.2 sj tk st⟩

#print axioms pair_survives
#print axioms contact_mixed
#print axioms contact_diagonal
#print axioms contact_path
#print axioms common_contact_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
