import BranchSharedProbe

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Classify every replacement of the pooled reading by a table of
    the supplied form. Agreement at the unit suffices. No decision
    principle on the existence of a witness is needed here. -/
theorem branch_named_return (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let overlay := fun m R B (T : X → X → Prop) i j =>
      T i j ∨ level m R (target Q i j) ∧ avoids B (target Q i j)
    let records := fun m R B T A => named A ∧
      ∀ j, query Q e j A ↔ query Q e j (overlay m R B T)
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R B T, SameViews Q T → ∀ A,
        (records m R B T A ↔
          (¬ finds m R (avoids B) ∧ (equal T A ∨ equal (cross T) A)) ∨
          (¬ ¬ finds m R (avoids B) ∧ blank A)) ∧
        (records m R B T A ↔ named A ∧
          ∀ S, SameViews Q S → ∀ i j, query S i j A ↔ query S i j (overlay m R B T)) := by
  intro equal move stage level finds opposite cross blank named query target avoids overlay records
  intro d m hd dd R B T t A
  have q := views_self Q
  have out := (branch_overlay_return w ee back face sq miss turn d m hd dd R B T t).2.2.2
  have probes := branch_shared_probe w ee back face sq miss
  obtain ⟨⟨j,hit⟩,other⟩ := probes T t
  have forward (h : records m R B T A) :
      (¬ finds m R (avoids B) ∧ (equal T A ∨ equal (cross T) A)) ∨
      (¬ ¬ finds m R (avoids B) ∧ blank A) := by
    rcases h.1 with a|no
    · obtain ⟨k,p⟩ := (probes A a).1
      obtain ⟨none,u⟩ := (out Q q e k).2.mp ((h.2 k).mp p)
      exact .inl ⟨none,(other A a).1.mp ⟨k,u,p⟩⟩
    right
    refine ⟨?_,no⟩
    intro none
    obtain ⟨_,_,y,_,p⟩ := (h.2 j).mpr ((out Q q e j).2.mpr ⟨none,hit⟩)
    exact no y j p
  have full (h : records m R B T A) (S : X → X → Prop) (s : SameViews Q S) (i k : X) :
      query S i k A ↔ query S i k (overlay m R B T) := by
    refine Iff.trans ?_ (out S s i k).2.symm
    rcases forward h with ⟨none,p⟩|⟨yes,no⟩
    · have a := h.1.resolve_right (fun nil => by
        obtain ⟨_,_,y,_,v⟩ := (h.2 j).mpr ((out Q q e j).2.mpr ⟨none,hit⟩)
        exact nil y j v)
      have law := (other A a).2.mp p S s i k
      exact ⟨fun u => ⟨none,law.mpr u⟩,fun u => law.mp u.2⟩
    refine ⟨?_,fun u => (yes u.1).elim⟩
    rintro ⟨_,_,y,_,v⟩
    exact (no y k v).elim
  refine ⟨⟨forward,?_⟩,fun h => ⟨h.1,full h⟩,fun h => ⟨h.1,h.2 Q q e⟩⟩
  rintro (⟨none,p⟩|⟨yes,no⟩)
  · have a : SameViews Q A := by
      rcases p with eq|eq
      · exact views_congr t eq
      exact views_congr (branch_crossing w ee back face sq miss T t).1 eq
    refine ⟨.inl a,?_⟩
    intro k
    have law := (other A a).2.mp p Q q e k
    exact Iff.trans ⟨fun u => ⟨none,law.mpr u⟩,fun u => law.mp u.2⟩ (out Q q e k).2.symm
  refine ⟨.inr no,?_⟩
  intro k
  refine ⟨?_,fun u => (yes ((out Q q e k).2.mp u).1).elim⟩
  rintro ⟨_,_,y,_,v⟩
  exact (no y k v).elim

#print axioms branch_named_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
