import NativeFlowBase

/-! A single table, with values on the point carrier. No unit, zero,
choice of coordinate frame or tag indicating which measurement is
being read occurs in the decoder. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (metric quadrance spread)
variable {A : X → X → X → Prop} {q : X}

def Missing (A : X → X → X → Prop) (a : X) :=
  (∃ x y, A x y a) ∧ ∃ r, ∀ s, ¬ A r s a

def Contact (A : X → X → X → Prop) (x y : X) :=
  ∃ a, A x y a ∧ Missing A a

def Diagonal (A : X → X → X → Prop) (a : X) := ∃ x, A x x a

def UnitMark (A : X → X → X → Prop) (a : X) :=
  (Diagonal A a ∨ Missing A a) ∧ ¬ Origin (Contact A) a

def IsQuadrance (A : X → X → X → Prop) :=
  ∃ a, Diagonal A a ∧ Origin (Contact A) a

def Rebuild (A : X → X → X → Prop) (x y q t : X) :=
  ∃ a, UnitMark A a ∧ metric (Contact A) a true x y q t

def Channel (Q : X → X → Prop) (e : X) (A : X → X → X → Prop) :=
  Agree A (quadrance Q e true) ∨ Agree A (spread Q e true)

def Repeatable (Q : X → X → Prop) (e : X) :=
  ∀ {x y q t}, metric Q e true x y q t → ¬ Q x y →
    ∀ r, ∃ s, metric Q e true r s q t

structure Decodes (Q : X → X → Prop) (e : X) (A : X → X → X → Prop) : Prop where
  contact : Equivalent Q (Contact A)
  unit : ∀ a, UnitMark A a ↔ a=e
  diagonal : ∀ a, Diagonal A a ↔ (IsQuadrance A ∧ Origin Q a) ∨ (¬ IsQuadrance A ∧ a=e)
  omitted : ∀ a, Missing A a ↔ (IsQuadrance A ∧ a=e) ∨ (¬ IsQuadrance A ∧ Origin Q a)
  read : ∀ x y q t, Rebuild A x y q t ↔ metric Q e true x y q t

/-- The comparison label is the unique attained value omitted from some
row. Its omission from the row at the origin certifies one direction. -/
theorem comparison (p : ReciprocalPanel Q e f i) (all : ∀ x y, ∃ a, A x y a)
    (rb : Radial Q e b) (axis : ∀ {x y a}, A x y a → Radial Q e a)
    (label : ∀ {x y a}, A x y a → (Q x y ↔ a=b))
    (copy : ∀ {x y a}, A x y a → ¬ Q x y → ∀ r, ∃ s, A r s a) :
    (∀ a, Missing A a ↔ a=b) ∧ Equivalent Q (Contact A) := by
  obtain ⟨o,ho⟩ := p.reflection.origin
  obtain ⟨v,_,edge⟩ := p.moves.radial_hit p.reflection p.projection
    (x:=e) (.inl rfl) (p.moves.unit_from_reflection p.reflection)
  have miss (a : X) : Missing A a ↔ a=b := by
    constructor
    · rintro ⟨⟨x,y,g⟩,r,none⟩
      have nz : ¬ ¬ Q x y := by
        intro ne
        obtain ⟨s,j⟩ := copy g ne r
        exact none s j
      exact p.moves.axis_stable p.reflection (axis g) rb (fun h => nz (fun k => h ((label g).mp k)))
    · rintro rfl
      obtain ⟨c,g⟩ := all e v
      exact ⟨⟨e,v,(label g).mp edge ▸ g⟩,o,fun y r => ho y ((label r).mpr rfl)⟩
  refine ⟨miss,?_⟩
  intro x y
  obtain ⟨a,g⟩ := all x y
  exact ⟨fun l => ⟨a,g,(miss _).mpr ((label g).mp l)⟩,
    fun ⟨_,u,m⟩ => (label u).mpr ((miss _).mp m)⟩

#print axioms comparison
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
