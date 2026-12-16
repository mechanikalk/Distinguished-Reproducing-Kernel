import NativeAxisFoundation
import NativeAxisAliases
import NativeAxisTransport
import NativeAxisReplay

/-! The mark must satisfy every reading it has. Before nonreturn has
been proved an existential choice of a favorable reading could discard
incompatible meanings. A single readable mark suffices to exclude that
ambiguity. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z a b c d u v w t k l : X}
open NativeIncidencePlane (Numeral)
open NativeClosureProof (Table Rule)
variable {xs ys p : List Nat} {n m : Nat} {T : Table} {r : Rule}

def Readable (Q : X → X → Prop) (e f i x : X) :=
  Mark Q e f x ∧ ∀ n, Numeral Q e f n x → PointCheck.meaning Q e f i n

theorem Readable.fresh (g : Readable Q e f i x) : NoReturn Q e f :=
  no_alias x g.1 g.2

theorem Readable.frame (g : Readable Q e f i x) (b : Bare Q e f i) : Frame Q e f i :=
  ⟨b.no_box,b.moves,b.reflection,b.projection,g.fresh⟩

theorem readable_iff (h : Frame Q e f i) (key : Numeral Q e f n x) :
    Readable Q e f i x ↔ PointCheck.meaning Q e f i n := by
  refine ⟨fun u => u.2 _ key,fun g => ⟨Mark.of_numeral key,?_⟩⟩
  intro j k
  exact (numeral_iff h key k).mp rfl ▸ g

/-- The original address fourteen expresses absence of a box.
It has a faithful reading as soon as the axis has no returns. -/
theorem writable_iff (b : Bare Q e f i) :
    (∃ x, Readable Q e f i x) ↔ NoReturn Q e f := by
  refine ⟨fun ⟨_,u⟩ => u.fresh,fun fresh => ?_⟩
  have h : Frame Q e f i := ⟨b.no_box,b.moves,b.reflection,b.projection,fresh⟩
  obtain ⟨x,key⟩ := number h 14
  refine ⟨x,(readable_iff h key).mpr ((PointCheck.unchanged 14).mpr ?_)⟩
  exact (union_original (by decide : 14<17)).mpr b.no_box

theorem writable_boundary (b : Bare Q e f i) (ho : Origin Q o) :
    ((∃ x, Readable Q e f i x) ↔ UniqueMachine Q e f) ∧
    ((∃ x, Readable Q e f i x) ↔ ¬ Accept Q e f o o e o) ∧
    ((∃ x, Readable Q e f i x) ↔ PointRecursion Q e f) :=
  let u := (writable_iff b).trans (boundary b ho).1.symm
  ⟨u,u.trans (boundary b ho).2.2.1,u.trans (boundary b ho).2.1⟩

/-- The behavior of the checker on every encoded question and every
script. The direct laws are separated from this comparison. -/
structure Comparison (Q : X → X → Prop) (e f : X) : Prop where
  tapes : ∀ xs, ∃ x, Pack Q e f xs x ∧ ∀ y, Pack Q e f xs y → y=x
  books : ∀ T, ∃ t, Book Q e f T t ∧ ∀ s, Book Q e f T s → s=t
  backward : ∀ t, Manual Q e f t → ∃ T, Book Q e f T t ∧ ∀ U, Book Q e f U t → U=T
  script : ∀ t x y k, Accept Q e f t x y k →
    ∃ p, Pack Q e f p k ∧ ∀ q, Pack Q e f q k → q=p
  replay : ∀ T t xs ys x y, Book Q e f T t → Pack Q e f xs x → Pack Q e f ys y →
    (∀ p k, Pack Q e f p k → (Accept Q e f t x y k ↔ LocalCheck.check T (xs,ys) p=true)) ∧
    (Entails Q e f t x y ↔ NativeClosureProof.Entails T (xs,ys)) ∧
    ((∃ k, Accept Q e f t x y k) ↔ ∃ p, LocalCheck.check T (xs,ys) p=true)

theorem compare (h : Frame Q e f i) : Comparison Q e f := by
  refine ⟨?_,?_,?_,fun _ _ _ _ => successful h,?_⟩
  · intro xs
    obtain ⟨x,g⟩ := pack h xs
    exact ⟨x,g,fun _ k => pack_single h k g⟩
  · intro T
    obtain ⟨t,g⟩ := book h T
    exact ⟨t,g,fun _ k => book_single h k g⟩
  · intro t m
    obtain ⟨T,g⟩ := read_manual m
    exact ⟨T,g,fun _ k => book_unique h k g⟩
  · intro _ _ _ _ _ _ t a b
    exact ⟨fun _ _ => replay_iff h t a b,entails_iff h t a b,accepts_iff h t a b⟩

#print axioms Readable.fresh
#print axioms writable_iff
#print axioms writable_boundary
#print axioms compare
end Concise.NativeIncidenceDiagram.LocalBook.Axis
