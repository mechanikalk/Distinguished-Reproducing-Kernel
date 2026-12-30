import RHColumns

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
variable {S : X → Prop} {K L : X → X → X → Prop} {g h : X}

/-- At a fixed shift, two readings at the same endpoint give the same trace. -/
def TraceAgreement (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (z : X) : Prop :=
  ∀ b t d, PathTrace Q e o S K L z b t → PathTrace Q e o S K L z b d → t = d

/-- At zero shift neither second coordinate moves away from the unit. -/
theorem columns_zero (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : Columns Q e o S K L o b u h v g) : h = e ∧ g = e := by
  have fixed : ∀ {n u h x j}, NormStep Q e o o n u h x j → h = e → j = e := by
    rintro n u h x j ⟨_,_,ou,hj,_⟩ he
    subst h
    have add := (ag_rows w am_refl ((am_zero w ou).mpr (.inl am_refl)) am_refl).mp hj
    exact pin (.inl rfl) ((an_group w).single add
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2)
  exact path (fun _ _ h _ g => h = e ∧ g = e) ⟨rfl,rfl⟩
    (fun _ _ _ _ _ _ _ _ _ _ _ ih _ first second =>
      ⟨fixed first ih.1,fixed second ih.2⟩)

/-- With both second coordinates equal to one, the determinant identity
    becomes u = v + norm(b). The trace adds exactly one to that norm. -/
theorem trace_zero (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (path : PathTrace Q e o S K L o b t) :
    Gaussian Q e o i b ∧ (¬ SameRow Q b o) ∧ ∃ d, NormAt Q e o b d ∧ IntrinsicSum Q d e t := by
  obtain ⟨u,h,v,g,col,a,ag,ta⟩ := path
  obtain ⟨he,ge⟩ := columns_zero w pin col
  subst h
  subst g
  obtain ⟨hb,nb,ru,_,rv,_,d,bd,_,_,ue,ve,area⟩ := columns_area w pin hi eq k' l' col
  have vd := (ag_rows w (am_congr w ve (am_one_right w rv) am_refl am_refl) am_refl
    (am_congr w ue (am_one_right w ru) am_refl am_refl)).mp area
  exact ⟨hb,nb,d,bd,az_difference w vd (an_swap w ta) ag⟩

/-- Equality of the endpoint images suffices even when the endpoint names differ. -/
theorem zero_same_image (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (same : SameImage Q e S b a)
    (left : PathTrace Q e o S K L o a t) (right : PathTrace Q e o S K L o b d) :
    t = d := by
  obtain ⟨ha,na,_,an',nt⟩ := trace_zero w pin hi eq k' l' left
  obtain ⟨_,_,_,bm,md⟩ := trace_zero w pin hi eq k' l' right
  have nm := norm_unique w (image_norm w pin hi eq ha na same an') bm
  exact pin (rw_exact pin (an_sum_axis w (norm_aligned w bm) am_unit md))
    ((an_group w).single ((ag_rows w nm am_refl am_refl).mp nt) md)

theorem zero_agreement (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    TraceAgreement Q e o S K L o := by
  intro b t d left right
  obtain ⟨hb,nb,_⟩ := trace_zero w pin hi eq k' l' left
  exact zero_same_image w pin hi eq k' l'
    ((same_image_iff w pin hi eq hb nb).mpr (associate_self w hi b)) left right

#print axioms TraceAgreement
#print axioms columns_zero
#print axioms trace_zero
#print axioms zero_same_image
#print axioms zero_agreement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
