import NativeAxisMachine
import NativeAxisPair

/-! Unfolding laws from the quantifiers over predicates. A successful
execution cannot introduce a script that has no finite construction. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z a b c d u v w t k l : X}

variable {r s : X}

namespace Run
theorem stop (ho : Origin Q o) : Run Q e f t x o x := fun _ base _ => base _ ho

theorem step (c : Cell Q e f k l s) (loc : Locate Q e f t k r) (row : Cell Q e f a b r)
    (g : Ready Q e f x a) (out : Cell Q e f b x z) (tail : Run Q e f t z l y) :
    Run Q e f t x s y :=
  fun P endp next => next _ _ _ _ _ _ _ _ c loc row g out (tail P endp next)

theorem tape (g : Run Q e f t x k y) : Tape Q e f k :=
  g (fun _ j => Tape Q e f j) (fun _ => Word.empty)
    (fun _ _ _ _ _ _ _ _ c _ _ _ _ prev => Word.push prev c.1 c)

theorem cases (g : Run Q e f t x s y) :
    (Origin Q s ∧ x=y) ∨
    ∃ k l r a b z, Cell Q e f k l s ∧ Locate Q e f t k r ∧ Cell Q e f a b r ∧
      Ready Q e f x a ∧ Cell Q e f b x z ∧ Run Q e f t z l y := by
  let F := fun x s => (Origin Q s ∧ x=y) ∨
    ∃ k l r a b z, Cell Q e f k l s ∧ Locate Q e f t k r ∧ Cell Q e f a b r ∧
      Ready Q e f x a ∧ Cell Q e f b x z ∧ Run Q e f t z l y
  exact (g (fun a b => Run Q e f t a b y ∧ F a b)
    (fun _ ho => ⟨stop ho,.inl ⟨ho,rfl⟩⟩)
    (fun _ _ _ _ _ _ _ _ c loc row inc out rest =>
      ⟨step c loc row inc out rest.1,.inr ⟨_,_,_,_,_,_,c,loc,row,inc,out,rest.1⟩⟩)).2

theorem at_empty (h : Three Q e f i) (ho : Origin Q o) :
    Run Q e f t x o y ↔ x=y := by
  constructor
  · intro g
    rcases g.cases with z | ⟨_,_,_,_,_,_,c,_⟩
    · exact z.2
    · exact False.elim (c.fresh h ho)
  · intro eq; subst y; exact stop ho

theorem at_cell (h : Three Q e f i) (c : Cell Q e f k l s) :
    Run Q e f t x s y ↔ ∃ r a b z, Locate Q e f t k r ∧ Cell Q e f a b r ∧
      Ready Q e f x a ∧ Cell Q e f b x z ∧ Run Q e f t z l y := by
  constructor
  · intro g
    rcases g.cases with z | ⟨_,_,_,_,_,_,d,rest⟩
    · exact False.elim (c.fresh h z.1)
    · obtain ⟨rfl,rfl⟩ := cell_injective h c d
      exact ⟨_,_,_,_,rest⟩
  · rintro ⟨_,_,_,_,loc,row,inc,out,rest⟩
    exact step c loc row inc out rest
end Run

theorem accept_empty (h : Three Q e f i) (ho : Origin Q o) :
    Accept Q e f t x y o ↔ Ready Q e f x y := by
  constructor
  · rintro ⟨z,g,inc⟩
    obtain rfl := (Run.at_empty h ho).mp g
    exact inc
  · exact fun g => ⟨_,Run.stop ho,g⟩

theorem accept_cell (h : Three Q e f i) (c : Cell Q e f k l s) :
    Accept Q e f t x y s ↔ ∃ r a b z, Locate Q e f t k r ∧ Cell Q e f a b r ∧
      Ready Q e f x a ∧ Cell Q e f b x z ∧ Accept Q e f t z y l := by
  constructor
  · rintro ⟨_,g,inc⟩
    obtain ⟨_,_,_,_,loc,row,ok,out,rest⟩ := (Run.at_cell h c).mp g
    exact ⟨_,_,_,_,loc,row,ok,out,_,rest,inc⟩
  · rintro ⟨_,_,_,_,loc,row,ok,out,_,rest,inc⟩
    exact ⟨_,Run.step c loc row ok out rest,inc⟩

#print axioms Run.cases
#print axioms accept_cell
end Concise.NativeIncidenceDiagram.LocalBook.Axis
