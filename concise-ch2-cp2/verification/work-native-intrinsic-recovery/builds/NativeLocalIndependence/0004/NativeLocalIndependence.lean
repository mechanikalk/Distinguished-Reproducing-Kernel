import NativeLocalDirect

/-! Removing any one of the three conditional repairs permits a
marked relation on which that repair fails. The finite examples use
the same three distinct marks on four points. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Interpretation)

private theorem vacuous {V : Interpretation} {n : Nat} (h : ¬ V n) : Restore V n :=
  fun t => False.elim (h t)

/-- Every two points have a common neighbor, so the first radial
contains only its mark. Its row cannot represent the second mark. -/
theorem missing_fork :
    ∃ (X : Type) (Q : X → X → Prop) (e f i : X), let V := meaning Q e f i
      Restore V 1 ∧ Restore V 14 ∧ ¬ Restore V 15 := by
  let e := (false,false)
  let f := (true,false)
  let i := (false,true)
  let Q := @Ne (Bool × Bool)
  have box : Box Q := separated_box.2
  have bad : ¬ LeanPencils Q e f := by
    intro h
    obtain ⟨a,_,ha⟩ := h.cover f
    have flip (b : Bool) : b ≠ !b := by cases b <;> intro g <;> exact Bool.noConfusion g
    have eq : e=a := ha.1.elim id (fun n =>
      False.elim (n ⟨(!a.1,true),fun g => Bool.noConfusion (congrArg Prod.snd g),
        fun g => flip _ (congrArg Prod.fst g)⟩))
    have ne : Q f e := fun g => Bool.noConfusion (congrArg Prod.fst g)
    exact ((ha.2.2.1 e (.inl rfl)).mpr ne) eq.symm
  have a : Restore (meaning Q e f i) 1 := vacuous bad
  have b : Restore (meaning Q e f i) 14 := vacuous (fun h => h box)
  exact ⟨_,Q,e,f,i,a,b,fun c => Three.no_box ⟨c,a,b⟩ box⟩

/-- The duplicated corner keeps a genuine fork repair while
violating rectangle exclusion. The grid cannot recover its ground. -/
theorem missing_grid :
    ∃ (X : Type) (Q : X → X → Prop) (e f i : X), let V := meaning Q e f i
      Restore V 15 ∧ Restore V 14 ∧ ¬ Restore V 1 := by
  obtain ⟨X,Q,e,f,i,_,p,_,r,_,_,_,_,_,box,_⟩ := Clone.counterexample
  have a : Restore (meaning Q e f i) 15 := by
    intro _
    refine ⟨[1,2,3,4,5],?_,?_,rfl⟩
    · intro h
      have ht : false=true := LocalCheck.present_iff.mpr h
      exact Bool.noConfusion ht
    · intro n hn
      repeat' (cases hn <;> first
        | exact p.grid | exact p.diagonal | exact p.rise | exact p.shear | exact r | rename_i hn)
  have b : Restore (meaning Q e f i) 14 := vacuous (fun h => h box)
  exact ⟨X,Q,e,f,i,a,b,fun c => Three.no_box ⟨a,c,b⟩ box⟩

/-- In the empty relation every row is empty and the zero strip
would have to identify two distinct marks. There is no fork. -/
theorem missing_exclusion :
    ∃ (X : Type) (Q : X → X → Prop) (e f i : X), let V := meaning Q e f i
      Restore V 15 ∧ Restore V 1 ∧ ¬ Restore V 14 := by
  let e := (false,false)
  let f := (true,false)
  let i := (false,true)
  let Q := fun _ _ : Bool × Bool => False
  have no : ¬ Fork Q := by
    rintro ⟨_,_,_,_,h,_⟩
    exact h
  have bad : ¬ LeanPencils Q e f := by
    intro h
    have same (a b c : Bool × Bool) : NativeIncidencePlane.Same Q a b c :=
      fun _ _ => Iff.rfl
    have eq := h.strip e e f (fun _ h => h)
      ⟨.inl rfl,.inl rfl,same _ _ _,e,e,⟨same _ _ _,same _ _ _⟩,.inl rfl,same _ _ _,same _ _ _⟩
    exact Bool.noConfusion (congrArg Prod.fst eq)
  have a : Restore (meaning Q e f i) 15 := vacuous no
  have b : Restore (meaning Q e f i) 1 := vacuous bad
  exact ⟨_,Q,e,f,i,a,b,fun c => no (Three.fork ⟨a,b,c⟩)⟩

theorem independent :
    (∃ (X : Type) (Q : X → X → Prop) (e f i : X), let V := meaning Q e f i
      Restore V 1 ∧ Restore V 14 ∧ ¬ Restore V 15) ∧
    (∃ (X : Type) (Q : X → X → Prop) (e f i : X), let V := meaning Q e f i
      Restore V 15 ∧ Restore V 14 ∧ ¬ Restore V 1) ∧
    (∃ (X : Type) (Q : X → X → Prop) (e f i : X), let V := meaning Q e f i
      Restore V 15 ∧ Restore V 1 ∧ ¬ Restore V 14) :=
  ⟨missing_fork,missing_grid,missing_exclusion⟩

#print axioms missing_fork
#print axioms missing_grid
#print axioms missing_exclusion
#print axioms independent
end Concise.NativeIncidenceDiagram.LocalBook
