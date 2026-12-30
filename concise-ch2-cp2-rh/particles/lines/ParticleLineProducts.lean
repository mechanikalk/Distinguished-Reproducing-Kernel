import ParticlePartnerReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P F' G' : X → X → Prop}
variable {K : X → X → X → Prop}
variable {e o f r t : X}

/-- The quadratic and cubic coordinates come from actual compact
    sections. The two ways to form each mixed cubic agree on every
    point of the carrier, including where a coordinate vanishes. -/
theorem particle_line_products (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a) :
    ∃ A' B' C' D' U' V' W',
      SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
      SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
      SectionSpan Q e o (fun _ => True) K U' ∧ SectionSpan Q e o (fun _ => True) K V' ∧
      SectionSpan Q e o (fun _ => True) K W' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
      SectionProduct Q e o G' G' C' ∧ SectionProduct Q e o F' A' D' ∧
      SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
      SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧
      SectionProduct Q e o G' B' V' := by
  have cr := rc_succ (count_one w) two
  have ct := rc_succ cr three
  obtain ⟨_,hi⟩ := turn_exists w
  obtain ⟨_,_,_,_,_,ht,_⟩ := am_inverse w (am_star_axis w (rc_self w ct)) (roc_live w cr three)
  obtain ⟨A',B',C',_,sa,sb,sc,_,quad⟩ := particle_second_basis w kc two three hi ht
  obtain ⟨D',U',V',W',sd,su,sv,sw,cube⟩ := particle_third_basis w kc two three hi ht
  let atPoint := fun (x : X) (H I J : X → X → Prop) =>
    ∀ u v z, H x u → I x v → J x z → am_mul Q e o u v z
  have laws : ∀ x, atPoint x F' F' A' ∧ atPoint x F' G' B' ∧ atPoint x G' G' C' ∧
      atPoint x F' A' D' ∧ atPoint x F' B' U' ∧ atPoint x F' C' V' ∧ atPoint x G' C' W' ∧
      atPoint x G' A' U' ∧ atPoint x G' B' V' := by
    intro x
    obtain ⟨a,b,point⟩ := particle_frame_at w x
    obtain ⟨A,B,C,D,U,V,W,terms⟩ := particle_plane_terms w point.1 point.2.1
    obtain ⟨xa,xb,xc,_⟩ := quad x A B C o ⟨a,b,D,U,V,W,point,terms,am_refl⟩
    obtain ⟨xd,xu,xv,xw⟩ := cube x D U V W ⟨a,b,A,B,C,point,terms⟩
    obtain ⟨aa,ab,bb,aA,bA,aC,bC⟩ := terms
    have aB := raq_cross w (aq_comm w ab point.2.1) aa bA
    have bB := raq_cross w ab bb aC
    obtain ⟨_,_,_,bf,ax⟩ := point
    obtain ⟨xe,xf⟩ := ap_coordinates w ax bf (ad_axis w aa)
    have fa : ∀ z, F' x z → SameRow Q a z := fun z hit => ap_unique w xe ((first x z).mp hit)
    have gb : ∀ z, G' x z → SameRow Q b z := fun z hit => ap_unique w xf ((second x z).mp hit)
    have same : ∀ {H : X → X → Prop} {y}, SectionSpan Q e o (fun _ => True) K H →
        H x y → ∀ z, H x z → SameRow Q y z :=
      fun {_ _} sec hit _ other => particle_section_single w kc two three sec hit other
    have lift : ∀ {H I J : X → X → Prop} {i j k}, am_mul Q e o i j k →
        (∀ z, H x z → SameRow Q i z) → (∀ z, I x z → SameRow Q j z) →
        (∀ z, J x z → SameRow Q k z) → atPoint x H I J :=
      fun {_ _ _ _ _ _} mul left right out u v z hu iv jz =>
        am_move w mul (left u hu) (right v iv) (out z jz)
    exact ⟨lift aa fa fa (same sa xa),lift ab fa gb (same sb xb),lift bb gb gb (same sc xc),
      lift aA fa (same sa xa) (same sd xd),lift aB fa (same sb xb) (same su xu),
      lift aC fa (same sc xc) (same sv xv),lift bC gb (same sc xc) (same sw xw),
      lift bA gb (same sa xa) (same su xu),lift bB gb (same sb xb) (same sv xv)⟩
  exact ⟨A',B',C',D',U',V',W',sa,sb,sc,sd,su,sv,sw,
    fun x => (laws x).1,fun x => (laws x).2.1,fun x => (laws x).2.2.1,
    fun x => (laws x).2.2.2.1,fun x => (laws x).2.2.2.2.1,fun x => (laws x).2.2.2.2.2.1,
    fun x => (laws x).2.2.2.2.2.2.1,fun x => (laws x).2.2.2.2.2.2.2.1,
    fun x => (laws x).2.2.2.2.2.2.2.2⟩

#print axioms particle_line_products
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
