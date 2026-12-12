import NativePositiveLogic

/-! Take the idempotents of the recovered product as the possible
signals. A single gate solves xy + z = e. Neither the domain of
signals nor this equation refers to a truth table. The comparison
with Boolean assignments needs witnesses on a finite list only. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeIncidencePlane (Origin Radial Plus Times Bit Both)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z : X}

def Idempotent (Q : X → X → Prop) (e f x : X) := Times Q e f x x x

def Stroke (Q : X → X → Prop) (e f x y z : X) :=
  ∃ t, Times Q e f x y t ∧ Plus Q e f t z e

def Pins (Q : X → X → Prop) (e f : X) (w : Nat → X) :=
  ∀ n, Idempotent Q e f (w n)

def Formula.Draw (Q : X → X → Prop) (e f : X) (w : Nat → X) : Formula → X → Prop
  | .atom n, z => z=w n
  | .nand a b, z => ∃ x y, a.Draw Q e f w x ∧ b.Draw Q e f w y ∧ Stroke Q e f x y z

def Forced (Q : X → X → Prop) (e f : X) (a : Formula) :=
  ∀ w : Nat → X, Pins Q e f w → a.Draw Q e f w e

def Formula.wires : Formula → List Nat → List Nat
  | .atom n, l => n :: l
  | .nand a b, l => a.wires (b.wires l)

theorem Formula.keep (p : Formula) {l : List Nat} {n : Nat} (hn : n ∈ l) :
    n ∈ p.wires l := by
  induction p generalizing l with
  | atom k => exact .tail _ hn
  | nand _ _ a b => exact a (b hn)

namespace Three
variable (h : Three Q e f i)
include h

theorem idempotent_iff (x : X) : Idempotent Q e f x ↔ Bit Q e x := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  constructor
  · intro t
    have rx := PencilMoves.product_axis t
    rcases p.origin_split r rx with ho|hn
    · exact .inl ho
    · exact .inr (PencilMoves.cancel_factor (p.full_rays r s) hn t (p.times_one r rx))
  · rintro (ho|eq)
    · exact (h.drawing_arithmetic.identities x x ho (PencilMoves.zero_axis ho)).2.2
    · subst x; exact p.times_one r (.inl rfl)

variable (ho : Origin Q o)
include ho

theorem pins_signal (v : Nat → Bool) : Pins Q e f (fun n => signal o e (v n)) :=
  fun n => (h.idempotent_iff _).mpr ((h.bit_iff ho _).mpr ⟨v n,rfl⟩)

theorem gate (a b : Bool) (z : X) :
    Stroke Q e f (signal o e a) (signal o e b) z ↔ z=signal o e (!(a && b)) := by
  have ha := (h.bit_iff ho (signal o e a)).mpr ⟨a,rfl⟩
  have hb := (h.bit_iff ho (signal o e b)).mpr ⟨b,rfl⟩
  constructor
  · rintro ⟨t,ht,hs⟩
    have eq := (h.bit_and ho a b t).mp ⟨ha,hb,ht⟩
    exact (h.bit_not ho (a && b) z).mp (eq ▸ hs)
  · intro eq
    exact ⟨_,((h.bit_and ho a b _).mpr rfl).2.2,(h.bit_not ho _ _).mpr eq⟩

/-- The encoding need agree only on wires physically tested by this formula. -/
theorem read_matching (a : Formula) (w : Nat → X) (v : Nat → Bool) {l : List Nat}
    (matchOn : ∀ n, n ∈ a.wires l → w n=signal o e (v n)) (z : X) :
    a.Draw Q e f w z ↔ z=signal o e (a.eval v) := by
  induction a generalizing z l with
  | atom n =>
    have eq := matchOn n (.head _)
    exact ⟨fun hz => Eq.trans hz eq,fun hz => Eq.trans hz eq.symm⟩
  | nand a b ia ib =>
    have left := ia (l:=b.wires l) matchOn
    have right := ib (l:=l) (fun n hn => matchOn n (a.keep hn))
    constructor
    · rintro ⟨x,y,hx,hy,t⟩
      obtain rfl := (left x).mp hx
      obtain rfl := (right y).mp hy
      exact (h.gate ho _ _ z).mp t
    · intro hz
      exact ⟨_,_,(left _).mpr rfl,(right _).mpr rfl,(h.gate ho (a.eval v) (b.eval v) z).mpr hz⟩

theorem encode_pins {w : Nat → X} (hw : Pins Q e f w) (l : List Nat) :
    ∃ v : Nat → Bool, ∀ n, n ∈ l → w n=signal o e (v n) := by
  induction l with
  | nil => exact ⟨fun _ => false,fun _ hn => nomatch hn⟩
  | cons k l ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨b,hb⟩ := (h.bit_iff ho _).mp ((h.idempotent_iff _).mp (hw k))
    refine ⟨fun n => if n=k then b else v n,fun n hn => ?_⟩
    change w n=signal o e (if n=k then b else v n)
    split
    · rename_i eq; exact eq.symm ▸ hb
    · rename_i ne
      cases hn with
      | head => exact False.elim (ne rfl)
      | tail _ t => exact hv _ t

theorem draw_signal (a : Formula) (v : Nat → Bool) (z : X) :
    a.Draw Q e f (fun n => signal o e (v n)) z ↔ z=signal o e (a.eval v) :=
  h.read_matching ho a _ v (l:=[]) (fun _ _ => rfl) z

omit ho in
theorem gate_output (hx : Idempotent Q e f x) (hy : Idempotent Q e f y) :
    ∃ z, Idempotent Q e f z ∧ ∀ u, Stroke Q e f x y u ↔ u=z := by
  obtain ⟨o,ho⟩ := h.ground.2.reflection.origin
  obtain ⟨a,rfl⟩ := (h.bit_iff ho _).mp ((h.idempotent_iff _).mp hx)
  obtain ⟨b,rfl⟩ := (h.bit_iff ho _).mp ((h.idempotent_iff _).mp hy)
  exact ⟨_,h.pins_signal ho (fun _ => !(a && b)) 0,h.gate ho a b⟩

omit ho in
theorem draw_unique (a : Formula) {w : Nat → X} (hw : Pins Q e f w) :
    ∃ z, Idempotent Q e f z ∧ ∀ y, a.Draw Q e f w y ↔ y=z := by
  obtain ⟨o,ho⟩ := h.ground.2.reflection.origin
  obtain ⟨v,hv⟩ := h.encode_pins ho hw (a.wires [])
  exact ⟨_,h.pins_signal ho (fun _ => a.eval v) 0,h.read_matching ho a w v hv⟩

omit ho in
theorem forced_iff (a : Formula) : Forced Q e f a ↔ Provable a := by
  obtain ⟨o,ho⟩ := h.ground.2.reflection.origin
  refine Iff.trans ?_ (proof_iff a).symm
  constructor
  · intro g v
    have eq := (h.draw_signal ho a v e).mp (g _ (h.pins_signal ho v))
    exact h.signal_inj ho eq.symm
  · intro g w hw
    obtain ⟨v,hv⟩ := h.encode_pins ho hw (a.wires [])
    apply (h.read_matching ho a w v hv e).mpr
    rw [g v]
    rfl

omit ho in
theorem refute_or_prove (a : Formula) :
    Provable a ∨ ∃ w z, Pins Q e f w ∧ Origin Q z ∧ a.Draw Q e f w z := by
  obtain ⟨o,ho⟩ := h.ground.2.reflection.origin
  rcases proof_or_counterexample a with p|⟨v,hv⟩
  · exact .inl p
  · exact .inr ⟨_,o,h.pins_signal ho v,ho,(h.draw_signal ho a v o).mpr (hv.symm ▸ rfl)⟩

#print axioms idempotent_iff
#print axioms gate_output
#print axioms draw_unique
#print axioms forced_iff
#print axioms refute_or_prove
end Three
end Concise.NativeIncidenceDiagram.LocalBook
