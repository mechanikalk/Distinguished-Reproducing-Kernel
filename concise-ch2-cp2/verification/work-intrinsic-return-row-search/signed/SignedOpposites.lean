import SignedFaceReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

variable {H J R N : X → X → Prop}

/-- The opposite of the unit is self-adjoint, so negating both
    points preserves the pairing even for a nonreal output. -/
theorem hs_two_negatives (w : rw_marked Q e o f M D P)
    (xu : IntrinsicSum Q x u o) (yv : IntrinsicSum Q y v o)
    (xy : ap_value Q e o x y a) : ap_value Q e o u v a := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨b,ab,_⟩ := (an_group w).inverse a
  have uy := hs_negate_pair w xu ab xy
  exact ah_right w uy (an_self w en) ((an_left w en).mpr yv)
    ((an_right w en uy.1).mpr (an_swap w ab))

theorem hs_slide_cell (w : rw_marked Q e o f M D P)
    (face : (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∨
      (∀ x y z, K x y z ↔ ac_partner Q e o x y z))
    (xu : IntrinsicSum Q x u o) (yv : IntrinsicSum Q y v o) (h : K x y z) : K u v z := by
  rcases face with k|l
  · obtain ⟨a,p,s⟩ := (k _ _ _).mp h
    exact (k _ _ _).mpr ⟨a,hs_two_negatives w xu yv p,s⟩
  obtain ⟨a,b,t,p,ab,s,r⟩ := (l _ _ _).mp h
  exact (l _ _ _).mpr ⟨a,b,t,hs_two_negatives w xu yv p,ab,s,r⟩

/-- The constant row found inside the table supplies a common zero
    for both opposite tests. The two indices keep their order. -/
theorem hs_face_opposites (h : hs_face K) (c : ConstantRow K j i) :
    (∀ x, ∃ u, IntrinsicSum (Links K) x u j) ∧
    (∀ x y u v t, IntrinsicSum (Links K) x u j → IntrinsicSum (Links K) y v j →
      (K u y t ↔ K x v t)) := by
  have showRow : ∃ e o f M D P, rw_marked (Links K) e o f M D P ∧ SameRow (Links K) j o ∧
      ((∀ x y z, K x y z ↔ ac_compact (Links K) e o x y z) ∨
       (∀ x y z, K x y z ↔ ac_partner (Links K) e o x y z)) := by
    obtain ⟨e,s|s⟩ := hs_face_runs.mp h
    · obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
      exact ⟨e,o,f,M,D,P,w,((hs_constant_cells w k l).1.mp c).1,.inl k⟩
    obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
    exact ⟨e,o,f,M,D,P,w,((hs_constant_cells w k l).2.mp c).1,.inr l⟩
  obtain ⟨e,o,_,_,_,_,w,jo,face⟩ := showRow
  constructor
  · intro x
    obtain ⟨u,xu,_⟩ := (an_group w).inverse x
    exact ⟨u,(ag_rows w am_refl am_refl jo).mpr xu⟩
  intro x y u v t xu yv
  have a := (ag_rows w am_refl am_refl jo).mp xu
  have b := (ag_rows w am_refl am_refl jo).mp yv
  exact ⟨hs_slide_cell w face (an_swap w a) b,hs_slide_cell w face a (an_swap w b)⟩

theorem hs_mate_right (h : hs_face K) :
    hs_mate K x y z ↔ ∃ i j v t, ConstantRow K j i ∧ IntrinsicSum (Links K) y v j ∧
      K x v t ∧ ac_recip (Links K) i j t z := by
  constructor
  · rintro ⟨i,j,u,t,c,xu,uy,r⟩
    obtain ⟨all,slide⟩ := hs_face_opposites h c
    obtain ⟨v,yv⟩ := all y
    exact ⟨i,j,v,t,c,yv,(slide _ _ _ _ _ xu yv).mp uy,r⟩
  rintro ⟨i,j,v,t,c,yv,xv,r⟩
  obtain ⟨all,slide⟩ := hs_face_opposites h c
  obtain ⟨u,xu⟩ := all x
  exact ⟨i,j,u,t,c,xu,(slide _ _ _ _ _ xu yv).mpr xv,r⟩

#print axioms hs_two_negatives
#print axioms hs_slide_cell
#print axioms hs_face_opposites
#print axioms hs_mate_right
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
