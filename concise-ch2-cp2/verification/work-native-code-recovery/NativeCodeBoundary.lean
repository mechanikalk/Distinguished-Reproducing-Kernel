import NativeCodeOrbitPairs
import NativeCodeInfiniteGrid
import NativeCodeInfiniteValue
import NativeCodeSize

/-! Exact values, the full group and the choice of a motion are
three different levels of information. The two examples also test
the geometric implications against changes of scale and size. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y}

namespace Orbit

def twiceValue (v : Val) := plus v.eval v.eval

theorem twice_inj (v w : Val) : twiceValue v=twiceValue w → v=w := by
  cases v <;> cases w <;> repeat' (first | decide | rename_i s; cases s)

def numeric (x y : Pt) := (K x y).eval
def doubled (x y : Pt) := twiceValue (K x y)

theorem same_group_distinct :
    (∀ g, Whole.Symmetry numeric g ↔ Whole.Symmetry doubled g) ∧
    numeric .origin .origin ≠ doubled .origin .origin :=
  ⟨fun g => (Whole.recode K Val.eval Val.eval_injective g).trans
    (Whole.recode K twiceValue twice_inj g).symm,by decide⟩

theorem reverse_turn :
    Whole.Symmetry K undo ∧ (∀ g, Whole.Symmetry K g → ∀ x, undo (g x)=g (undo x)) ∧
      turn (.A .p0)≠undo (.A .p0) := by
  refine ⟨⟨?_,?_,fun x => ⟨turn x,turn_four x⟩⟩,?_,by decide⟩
  · exact fun x y => (turn_preserves _ _).trans ((turn_preserves _ _).trans (turn_preserves x y))
  · exact fun {x y} eq => (turn_four x).symm.trans ((congrArg turn eq).trans (turn_four y))
  · intro g hg x
    unfold undo
    rw [natural_turn g hg,natural_turn g hg,natural_turn g hg]

/-- Recompute all entries at the successor. No state stores the kernel
as a separate field. Distinct tables and distinct presentations occur. -/
theorem entire_return :
    Whole.Complete extract SamePresentation ∧ Whole.Complete Sig PairOrbit ∧
    (∃ s t, extract s≠extract t) ∧
    ∀ s, (∀ t, (∀ x y, destination (extract s) x y ↔ pos t x=pos s y) ↔ t=step s) ∧
      Whole.action extract step s=(extract s,step s) ∧
      step (step (step (step s)))=s ∧ step (step s)≠s ∧ step s≠s ∧
      (∃ t, extract t=extract s ∧ step t=s) ∧
      (∀ t, extract s=extract t ↔
        t=s ∨ t=step s ∨ t=step (step s) ∨ t=step (step (step s))) ∧
      ∀ e f i, ¬ Axis.ConditionalBook (fun x y => read (extract s) x y=zeroVal) e f i :=
  ⟨complete,pair_complete,different_tables,fun s =>
    ⟨generated_iff s,returned s,four s,distinct s,changing s,predecessor s,fiber s,no_state_book s⟩⟩

end Orbit

/-- These joint tests are independent of the point numbering. -/
structure TableTests (K : X → X → Orbit.Val) (g : X → X) : Prop where
  symmetry : Whole.Symmetry K g
  forced : ∀ x y, Whole.Rule K Orbit.direction x y ↔ y=g x
  central : ∀ d, Whole.Symmetry K d → ∀ x, g (d x)=d (g x)
  fourth : ∀ x, g (g (g (g x)))=x
  period : ∃ x, g (g x)≠x
  incidence :
    let Q := fun x y => K x y=Orbit.zeroVal
    Fork Q ∧ ¬ Box Q ∧ (∀ x y, Q x y ↔ Q y x) ∧ (∀ x, ¬ Q x x) ∧
    (∃ o, Origin Q o ∧ ∀ x, Origin Q x → x=o) ∧ (∀ x y, SameRow Q x y → x=y)

theorem finite_test : TableTests Orbit.K Orbit.turn :=
  ⟨Orbit.turn_symmetry,Orbit.turn_iff,Orbit.natural_turn,Orbit.turn_four,
   ⟨_,Orbit.turn_square_ne⟩,Orbit.fork,Orbit.no_box,Orbit.symmetric,Orbit.irreflexive,
   ⟨_,Orbit.isolated,fun _ => Orbit.origin_iff.mp⟩,fun _ _ => Orbit.row_eq⟩

theorem infinite_test : TableTests Many.K Many.turn :=
  ⟨Many.turn_symmetry,Many.turn_iff,Many.central,Many.turn_four,
   ⟨_,Many.turn_square_ne 0⟩,Many.fork,Many.no_box,Many.symmetric,Many.irreflexive,
   ⟨_,Many.isolated,fun _ => Many.origin_iff.mp⟩,fun _ _ => Many.row_eq⟩

theorem joint_obstruction :
    ∃ (X : Type) (K : X → X → Orbit.Val) (g : X → X),
      let Q := fun x y => K x y=Orbit.zeroVal
      TableTests K g ∧ (∃ f : Nat → X, ∀ n m, SameRow Q (f n) (f m) → n=m) ∧
      (∀ e f, LeanPencils Q e f ↔ Origin Q e ∧ Origin Q f) ∧
      (∀ e f, ¬ PencilMoves Q e f) ∧ ∀ e f i, ¬ Axis.ConditionalBook Q e f i :=
  ⟨Many.Pt,Many.K,Many.turn,infinite_test,Many.infinite_rows,
    fun _ _ => Many.pencils_iff.trans (and_congr Many.origin_iff.symm Many.origin_iff.symm),
    Many.no_moves,Many.no_book⟩

#print axioms Orbit.same_group_distinct
#print axioms Orbit.reverse_turn
#print axioms Orbit.entire_return
#print axioms finite_test
#print axioms infinite_test
#print axioms joint_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile
