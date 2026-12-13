import NativeRoleCollisionMove

/-! A witness of noncommutation gives a second reading at every occupied
live value, with identical occurrences but disjoint incidence supports.
At the origin the converse recovers a concrete witness by reading a path. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {B : X → Prop}

def LabelCollision (Q : X → X → Prop) (K : X → X → X → Prop) (t w : X) :=
  CoLabel K t w ∧ t≠w ∧ (∃ i, Q i t) ∧ (∃ j, Q j w) ∧ ∀ i, Q i t → ¬ Q i w

theorem Expansion.swapped (g : Expansion Q K e f o B) (hit : K r s t) (nt : ¬ Origin Q t)
    (xy : Times Q e f x y a) (yx : Times Q e f y x b) (ne : a≠b) :
    ∃ u w, Times Q e f a u t ∧ Times Q e f b u w ∧ ¬ Origin Q u ∧
      PanelMove Q e f o t e w e ∧ K r s w ∧ LabelCollision Q K t w := by
  have rt := g.label_axis (z:=t) ⟨r,s,hit⟩
  obtain ⟨u,w,au,bw,nu,move,neq,nw⟩ := swapped_loop g.spine rt nt xy yx ne
  have rw := product_axis bw
  obtain ⟨i,_,it⟩ := collision_target g.spine g.contact rt nt
  obtain ⟨j,_,jw⟩ := collision_target g.spine g.contact rw nw
  exact ⟨u,w,au,bw,nu,move,g.extend hit move,g.profile move,neq,⟨i,it⟩,⟨j,jw⟩,
    collision_separated g.spine rt nt rw neq⟩

theorem Expansion.moving_iff (g : Expansion Q K e f o B) (hit : K r s t)
    (nt : ¬ Origin Q t) :
    OrderConflict Q e f ↔
      ∃ w, PanelMove Q e f o t e w e ∧ K r s w ∧ LabelCollision Q K t w := by
  constructor
  · rintro ⟨_,_,_,_,xy,yx,ne⟩
    obtain ⟨_,w,_,_,_,m,k,h⟩ := g.swapped hit nt xy yx ne
    exact ⟨w,m,k,h⟩
  rintro ⟨_,m,_,h⟩
  exact m.conflict g.spine h.2.1

theorem Expansion.origin_conflict_iff (g : Expansion Q K e f o B) (y : X) :
    OrderConflict Q e f ↔ ∃ w, K o y w ∧ e≠w := by
  constructor
  · intro h
    obtain ⟨w,_,k,l⟩ := (g.moving_iff (g.unit y) g.spine.unit).mp h
    exact ⟨w,k,l.2.1⟩
  rintro ⟨_,k,ne⟩
  exact g.origin_conflict k ne

theorem Expansion.every_collision_iff (g : Expansion Q K e f o B) :
    OrderConflict Q e f ↔
      ∀ r s t, K r s t → ¬ Origin Q t → ∃ w, K r s w ∧ LabelCollision Q K t w := by
  constructor
  · intro h r s t k nt
    obtain ⟨w,_,l⟩ := (g.moving_iff k nt).mp h
    exact ⟨w,l⟩
  intro h
  obtain ⟨_,k,l⟩ := h o e e (g.unit e) g.spine.unit
  exact g.origin_conflict k l.2.1

theorem Expansion.profile_conflict_iff (g : Expansion Q K e f o B) :
    OrderConflict Q e f ↔ ∃ w, CoLabel K e w ∧ e≠w := by
  apply (g.origin_conflict_iff e).trans
  exact exists_congr fun w => and_congr (g.unit_profile e w) Iff.rfl

theorem Expansion.conflict_enlarges (g : Expansion Q K e f o B) (h : OrderConflict Q e f)
    (k : K r s t) (nt : ¬ Origin Q t) (edge : Q i t) :
    ∃ w, K r s w ∧ CoLabel K t w ∧ Participation K i w ∧ ¬ Q i w ∧
      K i t o ∧ ¬ K i w o := by
  obtain ⟨w,v,l⟩ := (g.every_collision_iff.mp h) r s t k nt
  have role : Role K t w := .inr ⟨⟨r,s,k⟩,l.1⟩
  have no := l.2.2.2.2 i edge
  exact ⟨w,v,l.1,⟨i,t,.inl rfl,role.symm,.inl ((g.edges i t).mp edge)⟩,
    no,(g.zero_label i t).mp edge,fun q => no ((g.zero_label i w).mpr q)⟩

#print axioms LabelCollision
#print axioms Expansion.swapped
#print axioms Expansion.moving_iff
#print axioms Expansion.origin_conflict_iff
#print axioms Expansion.every_collision_iff
#print axioms Expansion.profile_conflict_iff
#print axioms Expansion.conflict_enlarges
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
