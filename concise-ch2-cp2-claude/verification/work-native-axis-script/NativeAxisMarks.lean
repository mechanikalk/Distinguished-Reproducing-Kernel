import NativeAxisLanguage

/-! Induction follows by applying the defining closure to the
conjunction of membership and the proposed invariant. Numbered
drawings enter the separate comparison and exclusion of cycles. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z a b c d u v w t k l : X}

open NativeIncidencePlane (Numeral)
/-- The sole extra property used past the unnumbered pencil laws
is that taking a unit step from a mark does not reach the origin.
The derivation from the joint conditions is separate. -/
def NoReturn (Q : X → X → Prop) (e f : X) :=
  ∀ x y, Mark Q e f x → Plus Q e f x e y → ¬ Origin Q y

structure Frame (Q : X → X → Prop) (e f i : X) : Prop where
  no_box : ¬ Box Q
  moves : PencilMoves Q e f
  reflection : Reflection Q e f i
  projection : Projection Q e f
  fresh : NoReturn Q e f

namespace Mark

theorem zero (g : Origin Q o) : Mark Q e f o :=
  fun _ init _ => init _ g

theorem step (g : Mark Q e f x) (s : Plus Q e f x e y) : Mark Q e f y :=
  fun S init next => next _ _ (g S init next) s

theorem induction (g : Mark Q e f x) (P : X → Prop)
    (init : ∀ z, Origin Q z → P z)
    (next : ∀ a b, Mark Q e f a → P a → Plus Q e f a e b → P b) : P x :=
  (g (fun t => Mark Q e f t ∧ P t) (fun _ h => ⟨zero h,init _ h⟩)
    (fun _ _ prev inc => ⟨prev.1.step inc,next _ _ prev.1 prev.2 inc⟩)).2

theorem cases (g : Mark Q e f x) : Origin Q x ∨ ∃ y, Mark Q e f y ∧ Plus Q e f y e x :=
  g.induction (fun t => Origin Q t ∨ ∃ y, Mark Q e f y ∧ Plus Q e f y e t)
    (fun _ h => .inl h) (fun _ _ m _ s => .inr ⟨_,m,s⟩)

theorem radial (g : Mark Q e f x) : Radial Q e x :=
  g (Radial Q e) (fun _ h => PencilMoves.zero_axis h) (fun _ _ _ s => s.1)

theorem numeral (g : Mark Q e f x) : ∃ n, Numeral Q e f n x :=
  g (fun z => ∃ n, Numeral Q e f n z) (fun _ h => ⟨0,h⟩)
    (fun a _ ⟨n,h⟩ s => ⟨n.succ,a,h,s⟩)

theorem of_numeral {n : Nat} (g : Numeral Q e f n x) : Mark Q e f x := by
  refine Nat.rec (motive := fun m => ∀ t, Numeral Q e f m t → Mark Q e f t)
    (fun _ h => zero h) ?_ n x g
  exact fun _ ih _ ⟨a,h,s⟩ => (ih a h).step s

theorem nonzero (g : Mark Q e f x) (h : Frame Q e f i) (s : Plus Q e f x e y) : ¬ Origin Q y :=
  h.fresh _ _ g s

theorem unit (h : Frame Q e f i) : Mark Q e f e := by
  obtain ⟨_,p,r,_,_⟩ := id h
  obtain ⟨o,ho⟩ := r.origin
  exact (zero ho).step (p.commute ho (p.plus_zero (.inl rfl) ho))

theorem add (g : Mark Q e f x) (h : Frame Q e f i) (m : Mark Q e f y)
    (s : Plus Q e f x y z) : Mark Q e f z := by
  obtain ⟨_,p,r,_,_⟩ := id h
  obtain ⟨_,ho⟩ := r.origin
  refine m.induction (fun a => ∀ b, Plus Q e f x a b → Mark Q e f b) ?_ ?_ z s
  · exact fun _ hz _ t => p.single ho (p.plus_zero g.radial hz) t ▸ g
  · intro a b ma ih inc y t
    obtain ⟨_,u⟩ := p.sum_exists ho g.radial ma.radial
    obtain ⟨_,v⟩ := p.sum_exists ho u.1 (.inl rfl)
    exact p.single ho (p.transport ho u inc v) t ▸ (ih _ u).step v

theorem mul (g : Mark Q e f x) (h : Frame Q e f i) (m : Mark Q e f y)
    (s : Times Q e f x y z) : Mark Q e f z := by
  obtain ⟨_,p,r,pr,_⟩ := id h
  refine m.induction (fun a => ∀ b, Times Q e f x a b → Mark Q e f b) ?_ ?_ z s
  · intro a hz b t
    have k : Times Q e f x a a := ⟨x,e,p.on_axis g.radial hz,p.on_axis (.inl rfl) hz,g.radial⟩
    exact (p.full_rays r pr).single k t ▸ zero hz
  · intro a b ma ih inc y t
    obtain ⟨_,u⟩ := p.product_exists r pr g.radial ma.radial
    exact (ih _ u).add h g (p.left_dist r pr h.no_box inc u (p.times_one r g.radial) t)

end Mark
#print axioms Mark.induction
#print axioms Mark.nonzero
#print axioms Mark.add
#print axioms Mark.mul
end Concise.NativeIncidenceDiagram.LocalBook.Axis
