import SectorProjection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X I J : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c m n : X}

/-- Two independently assignable witness positions. Lambda abstraction
    lets a word supply any two rows without a built-in product type. -/
def SectorSwitch (Q : X → X → Prop) (e : X) (x : X → X)
    (y : (X → X → X) → X) :=
  (SectorBit Q (x e) ∧ SectorBit Q (y (fun a _ => a))) ∨
  (¬ SectorBit Q (x e) ∧ SectorBit Q (y (fun _ b => b)))

theorem sector_switch_test (w : rw_marked Q e o f M D P)
    (link : ∀ x, SectorHit L x ↔ SectorBit Q x) (two : IntrinsicSum Q e e a) :
    SectorWordTest Q e o L a (SectorSwitch Q e) := by
  have bit : ∀ i : X → X → X, SectorWordTest Q e o L e
      (fun (_ : X → X) (y : (X → X → X) → X) => SectorBit Q (y i)) := by
    intro i
    have zero : rc_count Q e o o := rc_null am_refl
    refine sector_node (p:=fun _ (y : (X → X → X) → X) => y i)
      (A:=fun _ _ => True) (B:=fun _ _ => False)
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (.inr ⟨i,rfl⟩)
      (sector_leaf zero (.inl (fun _ _ => True.intro)))
      (sector_leaf zero (.inr (fun _ _ h => h))) ?_ ?_
    · exact fun _ _ h => ⟨fun _ => True.intro,fun _ => (link _).mp h⟩
    exact fun _ _ h => ⟨fun t => h ((link _).mpr t),False.elim⟩
  refine sector_node (p:=fun (x : X → X) _ => x e) two (.inl ⟨e,rfl⟩)
    (bit (fun a _ => a)) (bit (fun _ b => b)) ?_ ?_
  · intro x y h
    have hit := (link _).mp h
    exact ⟨fun t => (t.resolve_right (fun miss => miss.1 hit)).2,fun t => .inl ⟨hit,t⟩⟩
  intro x y h
  have miss := fun t => h ((link _).mpr t)
  exact ⟨fun t => (t.resolve_left (fun hit => miss hit.1)).2,fun t => .inr ⟨miss,t⟩⟩

/-- Four actual columns suffice. The representatives are the four
    assignments of origin and unit to the two witness positions. -/
theorem sector_switch_cover (w : rw_marked Q e o f M D P)
    (bits : ∀ x, SectorBit Q x ∨ ¬ SectorBit Q x)
    (yes : SectorBit Q e) (no : ¬ SectorBit Q o)
    (two : IntrinsicSum Q e e a) (three : IntrinsicSum Q a e b) (four : IntrinsicSum Q b e c) :
    ∃ S, SectorColumns Q e o (SectorSwitch Q e) c S ∧ ∀ y, S y := by
  let word := fun (u v : X) (j : X → X → X) => j u v
  let col := fun u v y => ∀ x, SectorSwitch Q e x (word u v) ↔ SectorSwitch Q e x y
  refine ⟨fun y => (((False ∨ col o o y) ∨ col o e y) ∨ col e o y) ∨ col e e y,?_,?_⟩
  · intro C start add
    have first := add o e _ (word o o) start ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    have next := add e a _ (word o e) first two
    exact add b c _ (word e e) (add a b _ (word e o) next three) four
  intro y
  have agree : ∀ u v, (SectorBit Q u ↔ SectorBit Q (y (fun a _ => a))) →
      (SectorBit Q v ↔ SectorBit Q (y (fun _ b => b))) → col u v y := by
    intro u v h k x
    constructor
    · rintro (⟨hit,t⟩|⟨miss,t⟩)
      · exact .inl ⟨hit,h.mp t⟩
      exact .inr ⟨miss,k.mp t⟩
    rintro (⟨hit,t⟩|⟨miss,t⟩)
    · exact .inl ⟨hit,h.mpr t⟩
    exact .inr ⟨miss,k.mpr t⟩
  have live : ∀ t, SectorBit Q t → (SectorBit Q e ↔ SectorBit Q t) :=
    fun _ h => ⟨fun _ => h,fun _ => yes⟩
  have dark : ∀ t, ¬ SectorBit Q t → (SectorBit Q o ↔ SectorBit Q t) :=
    fun _ h => ⟨fun t => (no t).elim,fun t => (h t).elim⟩
  rcases bits (y (fun a _ => a)) with l|l
  · rcases bits (y (fun _ b => b)) with r|r
    · exact .inr (agree e e (live _ l) (live _ r))
    exact .inl (.inr (agree e o (live _ l) (dark _ r)))
  rcases bits (y (fun _ b => b)) with r|r
  · exact .inl (.inl (.inr (agree o e (dark _ l) (live _ r))))
  exact .inl (.inl (.inl (.inr (agree o o (dark _ l) (dark _ r)))))

/-- No choice of two words can reproduce all columns. Change the first
    word's reading at the positive input and the second at the blank input. -/
theorem sector_switch_escape (bits : ∀ x, SectorBit Q x ∨ ¬ SectorBit Q x)
    (yes : SectorBit Q e) (no : ¬ SectorBit Q o)
    (u v : (X → X → X) → X) :
    ∃ y, ¬ (SectorSwitch Q e (fun _ => e) u ↔ SectorSwitch Q e (fun _ => e) y) ∧
         ¬ (SectorSwitch Q e (fun _ => o) v ↔ SectorSwitch Q e (fun _ => o) y) := by
  have flip : ∀ x, ∃ z, ¬ (SectorBit Q x ↔ SectorBit Q z) := by
    intro x
    rcases bits x with hit|miss
    · exact ⟨o,fun eq => no (eq.mp hit)⟩
    exact ⟨e,fun eq => miss (eq.mpr yes)⟩
  have first : ∀ y, SectorSwitch Q e (fun _ => e) y ↔ SectorBit Q (y (fun a _ => a)) :=
    fun _ => ⟨fun t => (t.resolve_right (fun miss => miss.1 yes)).2,fun t => .inl ⟨yes,t⟩⟩
  have second : ∀ y, SectorSwitch Q e (fun _ => o) y ↔ SectorBit Q (y (fun _ b => b)) :=
    fun _ => ⟨fun t => (t.resolve_left (fun hit => no hit.1)).2,fun t => .inr ⟨no,t⟩⟩
  obtain ⟨a,ha⟩ := flip (u (fun a _ => a))
  obtain ⟨b,hb⟩ := flip (v (fun _ b => b))
  let y := fun j : X → X → X => j a b
  exact ⟨y,fun eq => ha ((first u).symm.trans (eq.trans (first y))),
    fun eq => hb ((second v).symm.trans (eq.trans (second y)))⟩

#print axioms SectorSwitch
#print axioms sector_switch_test
#print axioms sector_switch_cover
#print axioms sector_switch_escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
