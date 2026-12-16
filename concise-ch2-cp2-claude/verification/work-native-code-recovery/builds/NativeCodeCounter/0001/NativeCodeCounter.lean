import NativeCodeOrbit

/-! The nontrivial components of the zero relation are paths with four
vertices. Their internal vertices are of type A and the leaves of type B.
Each opposite pair of phases gives one path. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit
open NativeIncidencePlane (Origin Radial)
open Pt

def opposite (r : Phase) := next (next r)

theorem opposite_twice (r : Phase) : opposite (opposite r)=r := by cases r <;> rfl

theorem shifted (r : Phase) : r≠opposite r := by cases r <;> decide

theorem qAA (r s : Phase) : Q (A r) (A s) ↔ s=opposite r := by
  change Val.one (relative r s)=Val.one .p2 ↔ _
  cases r <;> cases s <;> decide

theorem qAB (r s : Phase) : Q (A r) (B s) ↔ s=opposite r := qAA r s
theorem qBA (r s : Phase) : Q (B r) (A s) ↔ s=opposite r := qAA r s
theorem qBB (r s : Phase) : ¬ Q (B r) (B s) := fun t => Val.noConfusion t

theorem isolated : Origin Q origin := fun _ t => Val.noConfusion t

private theorem reversed {r s : Phase} : s=opposite r ↔ r=opposite s :=
  ⟨fun h => (opposite_twice r).symm.trans (congrArg opposite h.symm),
   fun h => (opposite_twice s).symm.trans (congrArg opposite h.symm)⟩

theorem symmetric (x y : Pt) : Q x y ↔ Q y x := by
  cases x <;> cases y
  case A.A r s => exact (qAA r s).trans (reversed.trans (qAA s r).symm)
  case A.B r s => exact (qAB r s).trans (reversed.trans (qBA s r).symm)
  case B.A r s => exact (qBA r s).trans (reversed.trans (qAB s r).symm)
  case B.B r s => exact ⟨fun t => False.elim (qBB _ _ t),fun t => False.elim (qBB _ _ t)⟩
  all_goals exact Iff.rfl

theorem irreflexive (x : Pt) : ¬ Q x x := by
  cases x with
  | origin => exact isolated _
  | A r => exact fun t => shifted r ((qAA r r).mp t)
  | B r => exact qBB r r

theorem fork : Fork Q := ⟨A .p0,B .p0,A .p2,fun h => Pt.noConfusion h,rfl,rfl⟩

variable {r s : Phase} {x y z w : Pt}

def Side (r : Phase) (x : Pt) := x=A r ∨ x=B r

theorem probeA : Q x (A (opposite r)) ↔ Side r x := by
  cases x with
  | origin =>
    exact ⟨fun h => False.elim (isolated _ h),fun h => h.elim Pt.noConfusion Pt.noConfusion⟩
  | A s =>
    apply ((qAA _ _).trans reversed).trans
    rw [opposite_twice]
    exact ⟨fun h => .inl (congrArg A h),fun h => h.elim (fun eq => by cases eq; rfl) Pt.noConfusion⟩
  | B s =>
    apply ((qBA _ _).trans reversed).trans
    rw [opposite_twice]
    exact ⟨fun h => .inr (congrArg B h),fun h => h.elim Pt.noConfusion (fun eq => by cases eq; rfl)⟩

theorem probeB : Q x (B (opposite r)) ↔ x=A r := by
  cases x with
  | origin => exact ⟨fun h => False.elim (isolated _ h),Pt.noConfusion⟩
  | A s =>
    apply ((qAB _ _).trans reversed).trans
    rw [opposite_twice]
    exact ⟨congrArg A,(fun eq => by cases eq; rfl)⟩
  | B s => exact ⟨fun h => False.elim (qBB _ _ h),Pt.noConfusion⟩

theorem side_unique (h : Side r x) (k : Side s x) : r=s := by
  rcases h with rfl|rfl
  · exact k.elim (fun eq => by cases eq; rfl) Pt.noConfusion
  · exact k.elim Pt.noConfusion (fun eq => by cases eq; rfl)

theorem opposite_radial (h : Side r x) (k : Side (opposite r) y) : Radial Q x y := by
  have side {t : Phase} {u v : Pt} (g : Side t u) (edge : Q u v) : Side (opposite t) v := by
    have flip := (symmetric _ _).mp edge
    rcases g with rfl|rfl
    · apply probeA.mp
      rw [opposite_twice]
      exact flip
    · exact .inl (probeB.mp (by rw [opposite_twice]; exact flip))
  right
  rintro ⟨v,a,b⟩
  exact shifted _ (side_unique (side h a) (side k b))

theorem origin_iff : Origin Q x ↔ x=origin := by
  refine ⟨fun g => ?_,fun eq => eq.symm ▸ isolated⟩
  cases x with
  | origin => rfl
  | A r => exact False.elim (g _ (probeA.mpr (.inl rfl)))
  | B r => exact False.elim (g _ (probeA.mpr (.inr rfl)))

theorem row_eq (h : SameRow Q x y) : x=y := by
  cases x with
  | origin => exact (origin_iff.mp (fun z hz => isolated z ((h z).mpr hz))).symm
  | A r => exact (probeB.mp ((h _).mp (probeB.mpr rfl))).symm
  | B r =>
    rcases probeA.mp ((h _).mp (probeA.mpr (.inr rfl))) with rfl|eq
    · exact False.elim (qBB _ _ ((h _).mpr (probeB.mpr rfl)))
    · exact eq.symm

theorem separation : RowSeparation Q := fun _ _ ne h => False.elim (ne (row_eq h))

private theorem common (ne : x≠y) (a : Q x z) (b : Q y z) :
    ∃ r, z=A (opposite r) ∧ Side r x := by
  cases z with
  | origin => exact False.elim (isolated _ ((symmetric _ _).mp a))
  | A t =>
    exact ⟨opposite t,congrArg A (opposite_twice t).symm,
      probeA.mp (by rw [opposite_twice]; exact a)⟩
  | B t =>
    have leaf {u : Pt} (h : Q u (B t)) : u=A (opposite t) :=
      probeB.mp (by rw [opposite_twice]; exact h)
    exact False.elim (ne ((leaf a).trans (leaf b).symm))

theorem no_box : ¬ Box Q := by
  rintro ⟨_,_,_,_,ne,diff,a,b,c,d⟩
  obtain ⟨_,rfl,h⟩ := common ne a b
  obtain ⟨_,rfl,k⟩ := common ne c d
  exact diff (congrArg (fun r => A (opposite r)) (side_unique h k))

#print axioms probeA
#print axioms probeB
#print axioms opposite_radial
#print axioms qAA
#print axioms symmetric
#print axioms irreflexive
#print axioms isolated
#print axioms origin_iff
#print axioms row_eq
#print axioms separation
#print axioms fork
#print axioms no_box
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit
