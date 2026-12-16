import NativeSeedIterationGraph

/-! Marked powers from the reciprocal panel. Multiplication along
any given path always works. Unique values at all exponents are
equivalent to excluding a return to zero, already detected by the
zero base. Only the last comparison uses the joint hypotheses. -/
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial)
open Projective (Mark RecGraph RecEquations TotalStep plus times exponent)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z u v w t a b : X}

namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem mark_add (mx : Mark Q e x) (my : Mark Q e y) (s : plus Q e x y z) : Mark Q e z := by
  refine my.induction (fun y => ∀ z, plus Q e x y z → Mark Q e z) ?_ ?_ z s
  · intro y ho z add
    obtain ⟨_,_,_,one⟩ := h.ring.plus _ _ mx.radial add.2.1
    exact ((one _ (h.ring.identities _ _ ho mx.radial).1).trans (one _ add).symm) ▸ mx
  · intro a b ma ih inc z add
    obtain ⟨_,_,u,_⟩ := h.ring.plus _ _ mx.radial ma.radial
    exact (ih _ u).step ((h.ring.plus_assoc _ _ _ _ _ _ mx.radial ma.radial h.ring.one u inc).mpr add)

theorem mark_mul (mx : Mark Q e x) (my : Mark Q e y) (p : times Q e x y z) : Mark Q e z := by
  refine my.induction (fun y => ∀ z, times Q e x y z → Mark Q e z) ?_ ?_ z p
  · intro y ho z mul
    obtain ⟨_,_,_,one⟩ := h.ring.times _ _ mx.radial mul.2.1
    have eq := (one _ mul).trans (one _ (h.ring.identities _ _ ho mx.radial).2.2).symm
    exact Mark.zero (eq.symm ▸ ho)
  · intro a b ma ih inc z mul
    obtain ⟨_,_,u,_⟩ := h.ring.times _ _ mx.radial ma.radial
    obtain ⟨_,ho,_⟩ := h.ring.zero
    exact h.mark_add (ih _ u) mx ((h.ring.distributive _ _ _ _ _ _ _ mx.radial ma.radial
      h.ring.one inc u (h.ring.identities _ _ ho mx.radial).2.1).mp mul)

theorem exponent_exists (ra : Radial Q e a) (mx : Mark Q e x) :
    ∃ z, Radial Q e z ∧ exponent Q e a x z := by
  obtain ⟨z,rz,g⟩ := rec_total (allowed:=Radial Q e) (init:=e)
    (step:=fun _ b c => times Q e b a c) h.ring.one
    (fun _ _ _ r => by obtain ⟨_,v,k,_⟩ := h.ring.times _ _ r ra; exact ⟨_,v,k⟩) mx
  exact ⟨z,rz,ra,g⟩

theorem exponent_value (clean : NoReturn Q e) (ra : Radial Q e a) (mx : Mark Q e x) :
    AxisValue Q e (exponent Q e a x) := by
  obtain ⟨z,rz,g,one⟩ := h.rec_value clean (allowed:=Radial Q e) (init:=e)
    (step:=fun _ b c => times Q e b a c) h.ring.one
    (fun _ _ _ r => h.ring.times _ _ r ra) mx
  exact ⟨z,rz,⟨ra,g⟩,fun _ p => one _ p.2⟩

theorem exponent_equations (clean : NoReturn Q e) (ra : Radial Q e a) :
    RecEquations Q e e (fun _ b c => times Q e b a c) (exponent Q e a) :=
  (h.rec_solution clean).mpr (fun _ _ => ⟨And.right,fun g => ⟨ra,g⟩⟩)

theorem exponent_succ (clean : NoReturn Q e) (mx : Mark Q e x) (s : plus Q e x e y) :
    exponent Q e a y z ↔ ∃ w, exponent Q e a x w ∧ times Q e w a z :=
  ⟨fun p => ((h.exponent_equations clean p.1).succ _ _ mx s _).mp p,
    fun ⟨_,p,g⟩ => ⟨p.1,p.2.next s g⟩⟩

theorem exponent_one (ra : Radial Q e a) : exponent Q e a e a := by
  obtain ⟨o,ho,ro,_⟩ := h.ring.zero
  have step := (h.ring.commutative _ _ _ h.ring.one ro).1.mp (h.ring.identities o e ho h.ring.one).1
  have unit := (h.ring.commutative _ _ _ ra h.ring.one).2.mp (h.ring.identities o a ho ra).2.1
  exact ⟨ra,(RecGraph.zero ho).next step unit⟩

theorem cube_exponent (two : plus Q e e e u) (three : plus Q e u e t)
    (sq : times Q e a a b) (mul : times Q e b a z) : exponent Q e a t z :=
  ⟨sq.1,((h.exponent_one sq.1).2.next two sq).next three mul⟩

theorem exponent_three (clean : NoReturn Q e) (two : plus Q e e e u) (three : plus Q e u e t) :
    exponent Q e a t z ↔ ∃ b, times Q e a a b ∧ times Q e b a z := by
  refine ⟨fun g => ?_,fun ⟨_,sq,mul⟩ => h.cube_exponent two three sq mul⟩
  obtain ⟨_,_,_,one⟩ := h.exponent_value clean g.1 ((h.mark_unit.step two).step three)
  obtain ⟨_,rb,sq,_⟩ := h.ring.times _ _ g.1 g.1
  obtain ⟨_,_,mul,_⟩ := h.ring.times _ _ rb g.1
  have eq := (one _ (h.cube_exponent two three sq mul)).trans (one _ g).symm
  exact ⟨_,sq,eq ▸ mul⟩

theorem return_iff_zero (ho : Origin Q o) : NoReturn Q e ↔ ¬ exponent Q e o o o := by
  constructor
  · intro clean g
    exact h.moves.unit_from_reflection h.reflection ((rec_zero clean ho).mp g.2 ▸ ho)
  · intro bad x y mx s hy
    obtain ⟨_,ra,g⟩ := h.exponent_exists (PencilMoves.zero_axis ho) mx
    have inc : plus Q e x e o := h.moves.zero_unique hy ho ▸ s
    exact bad ⟨g.1,g.2.next inc (h.ring.identities _ _ ho ra).2.2⟩

theorem return_iff_values : NoReturn Q e ↔
    ∀ a x, Radial Q e a → Mark Q e x → AxisValue Q e (exponent Q e a x) := by
  refine ⟨fun clean _ _ => h.exponent_value clean,fun all => ?_⟩
  obtain ⟨o,ho,ro,ne,_⟩ := h.ring.zero
  obtain ⟨_,_,_,one⟩ := all o o ro (Mark.zero ho)
  exact (h.return_iff_zero ho).mpr (fun g => ne ((one _ g).trans (one e ⟨ro,.zero ho⟩).symm))

#print axioms mark_add
#print axioms mark_mul
#print axioms exponent_exists
#print axioms exponent_value
#print axioms exponent_equations
#print axioms exponent_succ
#print axioms exponent_one
#print axioms cube_exponent
#print axioms exponent_three
#print axioms return_iff_zero
#print axioms return_iff_values
end ReciprocalPanel

theorem exponent_zero (clean : NoReturn Q e) (ho : Origin Q o) :
    exponent Q e a o z ↔ Radial Q e a ∧ z=e :=
  and_congr Iff.rfl (rec_zero clean ho)

theorem no_return (h : Three Q e f i) : NoReturn Q e := by
  intro x y mx s
  obtain ⟨n,k⟩ := ((Projective.mark_iff h x).mp mx).numeral
  exact h.mark_nonzero ⟨n,x,k,(projective_plus h _ _ _).mp s⟩

#print axioms exponent_zero
#print axioms no_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
