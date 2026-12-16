import SignedExactWhole

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidencePlane (Origin Radial)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

/-- A weaker test. Only triples moved by one and the same
    correspondence are compared. Even forward preservation suffices.
    No closure under mixing the witnesses of different triples. -/
theorem hs_exact_coherent (F G : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : G o o = F o o)
    (acting : ∃ H J, pmv_pair (Links (fun i j z => F i j = z)) H J ∧ H (F o o) c)
    (move : ∀ H J, pmv_pair (Links (fun i j z => F i j = z)) H J → H (F o o) c →
      ∀ i j u v z, H i u → H j v → H (F i j) z → G u v = z) :
    let Q := Links (fun i j z => F i j = z)
    let e := F o o
    c = e ∧ (∀ i j, G i j = F i j) ∧ (¬ ∀ t, Aligned Q e t) ∧
    (∀ a b, SameRow Q a b ↔
      (∀ k, F a k = F b k) ∧ (∀ k, F k a = F k b)) ∧
    (∀ i j z, SameRow Q (F i j) z → F i j = z) := by
  intro Q e
  obtain ⟨H,J,p,ec⟩ := acting
  have p' := hs_exact_add_origin p (hs_exact_anchor F left right)
  have ce : c = F o o :=
    (move _ _ p' (.inl ec) o o o o c (.inr ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩) (.inl ec)).symm.trans next
  subst c
  have same (i j : X) : G i j = F i j := move Eq Eq (hs_exact_id Q) rfl i j i j _ rfl rfl rfl
  have sat := hs_exact_saturate (hs_exact_id Q)
  have names (i j u v z : X) (iu : SameRow Q i u) (jv : SameRow Q j v)
      (tz : SameRow Q (F i j) z) : F u v = z :=
    (same u v).symm.trans (move _ Eq sat ⟨e,rfl,fun _ => Iff.rfl⟩ i j u v z
      ⟨i,rfl,iu⟩ ⟨j,rfl,jv⟩ ⟨_,rfl,tz⟩)
  have refl (i : X) : SameRow Q i i := fun _ => Iff.rfl
  have unique (i j z : X) : SameRow Q (F i j) z → F i j = z := names i j i j z (refl i) (refl j)
  refine ⟨rfl,same,?_,?_,unique⟩
  · intro flat
    have avoid (row : ∀ t, F e t = e) : False := by
      have all (i : X) : Q e i := .inl ⟨e,e,row i,row⟩
      apply many
      intro i
      obtain ⟨t,rfl|none,r⟩ := flat i
      · exact (unique o o i r).symm
      exact (none ⟨o,all o,(r o).mpr (.inr ⟨e,e,left i,row⟩)⟩).elim
    have zero : Origin Q o := by
      rintro j (⟨z,w,h,r⟩|⟨z,w,h,r⟩)
      · have ez : e = z := (left j).symm.trans h
        cases ez
        exact avoid (fun k => (r k).trans ((r o).symm.trans (right e)))
      have ez : e = z := (right j).symm.trans h
      cases ez
      exact avoid (fun k => (r k).trans ((r o).symm.trans (right e)))
    have trial := (hs_exact_trial zero).mp flat
    apply avoid
    intro j
    exact (same e j).symm.trans (move _ _ trial (.inl rfl) o j e j e
      (.inr ⟨rfl,rfl⟩) (.inl rfl) (.inl (left j)))
  intro a b
  constructor
  · intro r
    exact ⟨fun k => (names a k b k _ r (refl k) (refl _)).symm,
      fun k => (names k a k b _ (refl k) r (refl _)).symm⟩
  rintro ⟨first,second⟩ k
  constructor
  · rintro (⟨z,w,h,r⟩|⟨z,w,h,r⟩)
    · exact .inl ⟨z,w,(first k).symm.trans h,r⟩
    exact .inr ⟨z,w,(second k).symm.trans h,r⟩
  rintro (⟨z,w,h,r⟩|⟨z,w,h,r⟩)
  · exact .inl ⟨z,w,(first k).trans h,r⟩
  exact .inr ⟨z,w,(second k).trans h,r⟩

#print axioms hs_exact_coherent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
