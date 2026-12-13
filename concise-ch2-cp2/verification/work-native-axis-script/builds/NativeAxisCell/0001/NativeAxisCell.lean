import NativeAxisMarks

/-! The empty word is the origin. A nonempty word has a head, a tail,
and one more than the sum of the head and the square of their sum. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z a b c d u v w t k l : X}

theorem cell_exists (h : Three Q e f i) (a : Mark Q e f x) (b : Mark Q e f y) :
    ∃ z, Cell Q e f x y z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,g⟩ := p.sum_exists ho a.radial b.radial
  obtain ⟨_,k⟩ := p.product_exists r s g.1 g.1
  obtain ⟨_,j⟩ := p.sum_exists ho (PencilMoves.product_axis k) a.radial
  obtain ⟨_,t⟩ := p.sum_exists ho j.1 (.inl rfl)
  exact ⟨_,a,b,_,_,_,g,k,j,t⟩

namespace Cell
theorem last (g : Cell Q e f x y z) (h : Three Q e f i) :
    ∃ a, Mark Q e f a ∧ Plus Q e f a e z := by
  obtain ⟨mx,my,_,_,_,s,q,r,t⟩ := g
  have a := mx.add h my s
  exact ⟨_,(a.mul h a q).add h mx r,t⟩

theorem mark (g : Cell Q e f x y z) (h : Three Q e f i) : Mark Q e f z := by
  obtain ⟨_,m,t⟩ := g.last h
  exact m.step t

theorem fresh (g : Cell Q e f x y z) (h : Three Q e f i) : ¬ Origin Q z := by
  obtain ⟨_,m,t⟩ := g.last h
  exact m.nonzero h t

theorem single (g : Cell Q e f x y z) (h : Three Q e f i)
    (d : Cell Q e f x y w) : z=w := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,_,_,s,q,v,t⟩ := g
  obtain ⟨_,_,_,_,_,s',q',v',t'⟩ := d
  obtain rfl := p.single ho s s'
  obtain rfl := (p.full_rays r pr).single q q'
  obtain rfl := p.single ho v v'
  exact p.single ho t t'
end Cell

/-- The smallest collection of words, for a given alphabet of points. -/
def Word (Q : X → X → Prop) (e f : X) (A : X → Prop) (z : X) :=
  ∀ S : X → Prop, (∀ o, Origin Q o → S o) →
    (∀ a b t, A a → S b → Cell Q e f a b t → S t) → S z

namespace Word
variable {A : X → Prop}
theorem empty (g : Origin Q o) : Word Q e f A o := fun _ start _ => start _ g

theorem push (g : Word Q e f A y) (a : A x) (c : Cell Q e f x y z) :
    Word Q e f A z :=
  fun S start step => step _ _ _ a (g S start step) c

theorem mark (g : Word Q e f A z) (h : Three Q e f i) : Mark Q e f z :=
  g (Mark Q e f) (fun _ => Mark.zero) (fun _ _ _ _ _ c => c.mark h)

theorem induction (g : Word Q e f A z) (P : X → Prop)
    (start : ∀ o, Origin Q o → P o)
    (step : ∀ a b t, A a → Word Q e f A b → P b → Cell Q e f a b t → P t) : P z :=
  (g (fun x => Word Q e f A x ∧ P x) (fun _ ho => ⟨empty ho,start _ ho⟩)
    (fun _ _ _ ha prev c => ⟨prev.1.push ha c,step _ _ _ ha prev.1 prev.2 c⟩)).2

theorem cases (g : Word Q e f A z) :
    Origin Q z ∨ ∃ a b, A a ∧ Word Q e f A b ∧ Cell Q e f a b z :=
  g.induction (fun t => Origin Q t ∨ ∃ a b, A a ∧ Word Q e f A b ∧ Cell Q e f a b t)
    (fun _ h => .inl h) (fun _ _ _ a b _ c => .inr ⟨_,_,a,b,c⟩)
end Word

end Concise.NativeIncidenceDiagram.LocalBook.Axis
