import Results
import JointHistory
import ThroughKernel

/-!
The three implications are exactly those in Results.target. Test all three
under the same joint-return condition. The moving six-site presentation
in JointHistory supplies a stronger, independently readable instance.
-/
set_option genInjectivity false
set_option maxHeartbeats 2500000
namespace Concise.NativeIncidenceDiagram.SymmetryTest
open Joint

variable {X : Type}

def jointEvent (D : Data X) (j : X → X) (s : X) : Data X × X :=
  (rebuild {D with k := pull j D.k},j s)

structure JointTest (L : Law X) (Q : X → X → Prop) (j : X → X)
    (xs : List X) (D : Data X) : Prop where
  datum : FullDatum L D.k Q j
  complete : CompleteTuples L D.k
  identifies : Joint.Recognizes D.k
  selects : ∀ x y, D.k x y < 0 ↔ y = j x
  symmetric : ∀ x y, D.k x y = D.k y x
  sites : Enumeration xs
  positive : ∀ x, 0 < D.mass x
  uses : D.rule = product xs D.mass
  assoc : ∀ A B C, D.rule (D.rule A B) C = D.rule A (D.rule B C)
  reads : observe D.rule (tag D.k) = D.mass
  fixed : rebuild D = D
  transport : ∀ g, Perm g → L g →
    (∀ x, D.mass (g x) = D.mass x) ∧
    ∀ A B, pull g (D.rule A B) = D.rule (pull g A) (pull g B)
  history : ∀ s, jointEvent D j s = (D,j s) ∧ jointEvent D j (j s) = (D,s)

def JointlyRealized (Q : X → X → Prop) :=
  ∃ L j xs D, JointTest L Q j xs D

theorem jointTest_of_square {L : Law X} {Q : X → X → Prop} {j : X → X}
    {H : Kernel X} {xs : List X} (d : FullDatum L H Q j)
    (t : CompleteTuples L H) (r : Joint.Recognizes H)
    (gen : ∀ x y, H x y < 0 ↔ y = j x) (sym : ∀ x y, H x y = H y x)
    (sq : Reproduces xs H)
    (assoc : let C := product xs (fun _ => 1)
             ∀ A B E, C (C A B) E = C A (C B E)) :
    JointTest L Q j xs (weighted xs H (fun _ => 1)) := by
  have enum : Enumeration xs := ⟨sq.1,sq.2.1⟩
  have pos : ∀ _x : X, (0 : Rat) < 1 := fun _ => by decide +kernel
  have fix := (joint_iff enum r _ pos).mpr ⟨rfl,sq.2.2⟩
  refine ⟨d,t,r,gen,sym,enum,pos,rfl,assoc,observe_product enum r _,fix,
    fun _ p _ => ⟨fun _ => rfl,natural_product enum p _ (fun _ => rfl)⟩,?_⟩
  intro s
  have same : pull j H = H := funext fun x => funext fun y => d.returns x y
  have out (u : X) :
      jointEvent (weighted xs H (fun _ => 1)) j u = (weighted xs H (fun _ => 1),j u) := by
    unfold jointEvent
    change (rebuild (weighted xs (pull j H) (fun _ => 1)),j u) = _
    rw [same,fix]
  exact ⟨out s,(out (j s)).trans (congrArg _ (d.twice s))⟩

theorem six_passes : JointlyRealized Six.Q :=
  ⟨Six.law,Six.turn,Six.sites,Six.canonical Six.K,
    jointTest_of_square Six.datum Six.complete_tuples (recognizes_of_pairs Six.pair_complete)
      Six.generated Six.symmetric Six.unweighted (Six.associative _)⟩

namespace Four

theorem recognizes : Joint.Recognizes K := by
  rintro ⟨s,i⟩ ⟨t,j⟩
  cases s <;> cases t <;> cases i <;> cases j <;> decide +kernel

theorem symmetric : ∀ x y, K x y = K y x := by
  rintro ⟨s,i⟩ ⟨t,j⟩
  cases s <;> cases t <;> cases i <;> cases j <;> decide +kernel

theorem associative (w : Mass Pt) (A B C : Kernel Pt) :
    product sites w (product sites w A B) C = product sites w A (product sites w B C) := by
  funext x y
  simp [product,sites,List.sum_cons]
  grind only

theorem passes : JointlyRealized Q :=
  ⟨law,turn,sites,weighted sites K (fun _ => 1),
    jointTest_of_square datum complete_tuples recognizes generated symmetric reproduce
      (associative _)⟩
end Four

theorem joint_failures :
    (JointlyRealized Six.Q ∧ Fork Six.Q ∧ ¬ Box Six.Q ∧
      (∀ a b, ¬ First Six.Q a b) ∧ ∀ a b c, ¬ Third Six.Q a b c) ∧
    (JointlyRealized Four.Q ∧ Four.e ≠ Four.f ∧ Four.e ≠ Four.i ∧ Four.f ≠ Four.i ∧
      LeanPencils Four.Q Four.e Four.f ∧ Box Four.Q ∧
      ¬ Second Four.Q Four.e Four.f Four.i) :=
  ⟨⟨six_passes,Six.fork,Six.no_box,Six.fails_first,Six.fails_third⟩,
   ⟨Four.passes,Four.marks.1,Four.marks.2.1,Four.marks.2.2,
     Four.grid,Four.box,Four.fails_second _⟩⟩

theorem not_derivable_joint :
    ¬ (∀ (Y : Type) (R : Y → Y → Prop), JointlyRealized R →
        ∃ e f i, LocalBook.Pressure R e f i) := by
  intro h
  obtain ⟨e,f,i,p⟩ := h _ _ six_passes
  exact Six.no_pressure e f i p

#print axioms jointTest_of_square
#print axioms six_passes
#print axioms Four.recognizes
#print axioms Four.symmetric
#print axioms Four.associative
#print axioms Four.passes
#print axioms joint_failures
#print axioms not_derivable_joint
end Concise.NativeIncidenceDiagram.SymmetryTest
