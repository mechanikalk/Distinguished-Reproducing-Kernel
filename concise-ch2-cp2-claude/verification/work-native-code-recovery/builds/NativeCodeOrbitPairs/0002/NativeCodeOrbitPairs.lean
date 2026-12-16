import NativeCodeWhole
import NativeCodeOrbitGroup

/-! The two diagonal entries identify the kinds of the endpoints.
Once a non-origin first endpoint has been aligned by a quarter-turn
power, the directed entry fixes the second endpoint. If the first
endpoint is the origin we can align the second freely. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit
open Pt

def Sig (u : Pt × Pt) : Val × Val × Val :=
  (K u.1 u.1,K u.1 u.2,K u.2 u.2)

def PairOrbit (u v : Pt × Pt) :=
  ∃ g, Whole.Symmetry K g ∧ g u.1=v.1 ∧ g u.2=v.2

private def align : Phase → Pt → Pt
  | .p0, x => x
  | .p1, x => turn x
  | .p2, x => turn (turn x)
  | .p3, x => turn (turn (turn x))

private theorem aligned (r : Phase) : Whole.Symmetry K (align r) := by
  have inc {g : Pt → Pt} (hg : Whole.Symmetry K g) :
      Whole.Symmetry K (fun x => turn (g x)) := by
    refine ⟨fun x y => (turn_preserves _ _).trans (hg.preserves x y),?_,?_⟩
    · intro x y eq
      exact hg.inj ((turn_four _).symm.trans ((congrArg (fun z => turn (turn (turn z))) eq).trans
        (turn_four _)))
    · intro y
      obtain ⟨x,eq⟩ := hg.onto (turn (turn (turn y)))
      exact ⟨x,(congrArg turn eq).trans (turn_four y)⟩
  have base : Whole.Symmetry K (fun x => x) :=
    ⟨fun _ _ => rfl,fun h => h,fun x => ⟨x,rfl⟩⟩
  cases r
  · exact base
  · exact inc base
  · exact inc (inc base)
  · exact inc (inc (inc base))

private theorem diagonal_align (x y : Pt) (d : K x x = K y y) : ∃ r, align r x = y := by
  cases x <;> cases y
  case origin.origin => exact ⟨.p0,rfl⟩
  case A.A r s => exact ⟨relative r s,by cases r <;> cases s <;> rfl⟩
  case B.B r s => exact ⟨relative r s,by cases r <;> cases s <;> rfl⟩
  all_goals cases d

private def thin : Val → Val
  | .unit => .unit
  | .one r => .one r
  | .two r => .one r

private theorem thin_row (r : Phase) (x : Pt) : thin (K (B r) x) = K (A r) x := by
  cases x <;> rfl

private theorem anchor (w x y : Pt) (hw : w≠origin) (d : K x x = K y y)
    (entry : K w x = K w y) : x=y := by
  cases w with
  | origin => exact False.elim (hw rfl)
  | A r => exact locate r x y d entry
  | B r =>
    exact locate r x y d
      ((thin_row r x).symm.trans ((congrArg thin entry).trans (thin_row r y)))

private theorem from_entries (x y z w : Pt)
    (d : K x x=K z z) (entry : K x y=K z w) (e : K y y=K w w) :
    PairOrbit (x,y) (z,w) := by
  by_cases hz : z=origin
  · subst z
    obtain ⟨r,eq⟩ := diagonal_align y w e
    refine ⟨align r,aligned r,?_,eq⟩
    cases x
    · cases r <;> rfl
    · cases d
    · cases d
  · obtain ⟨r,eq⟩ := diagonal_align x z d
    have g := aligned r
    have h := (g.preserves x y).trans entry
    rw [eq] at h
    exact ⟨align r,g,eq,anchor z _ _ hz ((g.preserves y y).trans e) h⟩

theorem pair_complete : Whole.Complete Sig PairOrbit := by
  rintro ⟨x,y⟩ ⟨z,w⟩
  constructor
  · intro h
    exact from_entries x y z w (congrArg Prod.fst h) (congrArg (fun u => u.2.1) h)
      (congrArg (fun u => u.2.2) h)
  · rintro ⟨g,h,a,b⟩
    change g x=z at a
    change g y=w at b
    subst z w
    change (K x x,K x y,K y y) = (K (g x) (g x),K (g x) (g y),K (g y) (g y))
    rw [h.preserves,h.preserves,h.preserves]

theorem pair_descent {I : Type} (P : Pt × Pt → I → Prop) :
    Whole.Invariant PairOrbit P ↔ Whole.Reads Sig P :=
  pair_complete.descent P

theorem natural_iff_rule (P : Pt → Pt → Prop) :
    Whole.Natural K P ↔ ∃ r, ∀ x y, P x y ↔ Whole.Rule K r x y := by
  constructor
  · intro natural
    have forward (u v : Pt × Pt) (h : PairOrbit u v) : P u.1 u.2 → P v.1 v.2 := by
      obtain ⟨g,hg,a,b⟩ := h
      intro p
      exact a ▸ b ▸ natural g hg _ _ p
    have inv : Whole.Invariant PairOrbit (fun u (_ : Unit) => P u.1 u.2) := by
      intro u v h _
      exact ⟨forward u v h,forward v u ((pair_complete v u).mp ((pair_complete u v).mpr h).symm)⟩
    obtain ⟨test,ok⟩ := (pair_descent _).mp inv
    exact ⟨fun a b c => test (a,b,c) (),fun x y => ok (x,y) ()⟩
  · rintro ⟨r,law⟩ g h x y p
    exact (law _ _).mpr (Whole.rule_natural K r g h x y ((law x y).mp p))

def singleEntry (u : Pt × Pt) := K u.1 u.2

theorem single_entry_incomplete : ¬ Whole.Complete singleEntry PairOrbit := by
  intro h
  obtain ⟨_,_,a,b⟩ := (h (origin,origin) (origin,A .p0)).mp rfl
  exact Pt.noConfusion (a.symm.trans b)

theorem equality_needs_more :
    let P := fun (u : Pt × Pt) (_ : Unit) => u.1=u.2
    Whole.Invariant PairOrbit P ∧ ¬ Whole.Reads singleEntry P := by
  constructor
  · rintro u v ⟨g,h,a,b⟩ _
    exact ⟨fun eq => a.symm.trans ((congrArg g eq).trans b),
      fun eq => h.inj (a.trans (eq.trans b.symm))⟩
  · rintro ⟨_,law⟩
    exact Pt.noConfusion ((law (origin,A .p0) ()).mpr ((law (origin,origin) ()).mp rfl))

#print axioms pair_complete
#print axioms pair_descent
#print axioms natural_iff_rule
#print axioms single_entry_incomplete
#print axioms equality_needs_more
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit
