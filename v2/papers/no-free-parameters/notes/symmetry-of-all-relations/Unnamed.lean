import DomainResults

/-! Admissible relationships without named sites. Each answer uses only
the value of the corresponding entry of the kernel. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest
namespace Joint
variable {X : Type} {H A B : Kernel X} {L : Law X}

def ReadsEntry (H A : Kernel X) :=
  ∀ x y z w, H x y = H z w → A x y = A z w

def Unnamed (H : Kernel X) : Domain X := fun A => Generated H A ∧ ReadsEntry H A

theorem pair_of_tuples (full : CompleteTuples L H)
    (diag : ∀ x y, H x x = H y y) (sym : ∀ x y, H x y = H y x) :
    PairComplete L H := by
  let pair := fun x y : X => fun b : Bool => if b then y else x
  intro x y z w
  have test := full Bool (pair x y) (pair z w)
  constructor
  · intro eq
    have same (i j : Bool) : H (pair x y i) (pair x y j) = H (pair z w i) (pair z w j) := by
      cases i <;> cases j
      · exact diag x z
      · exact eq
      · exact (sym y x).trans (eq.trans (sym z w))
      · exact diag y w
    obtain ⟨g,p,l,h⟩ := test.mp same
    exact ⟨g,p,l,h false,h true⟩
  · rintro ⟨g,p,l,hx,hy⟩
    exact test.mpr ⟨g,p,l,fun b => by cases b; exact hx; exact hy⟩ false true

theorem reads_iff_invariant (p : PairComplete L H) :
    ReadsEntry H A ↔ ∀ g, Perm g → L g → Preserves A g := by
  constructor
  · intro r g b l x y
    exact (r x y _ _ ((p _ _ _ _).mpr ⟨g,b,l,rfl,rfl⟩)).symm
  · intro r x y z w eq
    obtain ⟨g,b,l,rfl,rfl⟩ := (p _ _ _ _).mp eq
    exact (r g b l x y).symm

/-- Exactly the reproduced tables whose entries are determined by a
single comparison. Product closure uses the symmetries on the full carrier. -/
structure UnnamedReturn (C : Rule X) (H : Kernel X) : Prop where
  unit : Unnamed H H
  out : outputs C (Unnamed H) = Unnamed H
  fixed : ∀ A, Unnamed H A → supported C H A
  law : ∀ A B, Unnamed H A → Unnamed H B → insert C H A B = C A B
  rebuild : Unnamed (C H H) = Unnamed H

theorem unnamed_return {D : Data X} {xs : List X} {Q : X → X → Prop} {j : X → X}
    (t : JointTest L Q j xs D) (diag : ∀ x y, D.k x x = D.k y y) :
    UnnamedReturn D.rule D.k := by
  have p := pair_of_tuples t.complete diag t.symmetric
  have d := extends_joint t
  have included : Unnamed D.k D.k := ⟨d.includes,fun _ _ _ _ h => h⟩
  have sup : ∀ F, Unnamed D.k F → supported D.rule D.k F :=
    fun _ a => (d.maximal _).mp a.1
  refine ⟨included,?_,sup,fun _ _ a b => d.law _ _ a.1 b.1,
    congrArg Unnamed (sup _ included).1⟩
  funext F
  apply propext
  constructor
  · rintro ⟨U,V,u,v,rfl⟩
    refine ⟨d.closed _ _ u.1 v.1,(reads_iff_invariant p).mpr ?_⟩
    intro g b l
    have eu : pull g U = U := funext fun x => funext fun y =>
      (reads_iff_invariant p).mp u.2 g b l x y
    have ev : pull g V = V := funext fun x => funext fun y =>
      (reads_iff_invariant p).mp v.2 g b l x y
    have eq := (t.transport g b l).2 U V
    rw [eu,ev] at eq
    exact fun x y => congrFun (congrFun eq x) y
  · exact fun f => ⟨D.k,F,included,f,(sup F f).1⟩

#print axioms pair_of_tuples
#print axioms reads_iff_invariant
#print axioms unnamed_return
end Joint

namespace BoolTest.Eight
open Joint
theorem constant_diag (x : Pt) : K x x = 3/4 := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem unnamed_obstruction :
    UnnamedReturn D.rule K ∧ Unnamed K Z ∧ Unnamed K (profile D.mass) ∧
    LeanPencils Q e f ∧ Box Q ∧ ¬ Second Q e f i ∧
    ∀ x y z, ¬ LocalBook.Pressure Q x y z := by
  refine ⟨unnamed_return passes (fun x y => (constant_diag x).trans (constant_diag y).symm),
    ⟨indicator_inside,?_⟩,⟨mass_inside,fun _ _ _ _ _ => rfl⟩,grid,box,fails_second,no_pressure⟩
  intro x y z w eq
  unfold Z indicator
  rw [eq]

#print axioms constant_diag
#print axioms unnamed_obstruction
end BoolTest.Eight
end Concise.NativeIncidenceDiagram.SymmetryTest
