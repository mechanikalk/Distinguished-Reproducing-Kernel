import NativeCodeSolution

/-! Changing the second mark. The scalar conclusions use agreement of
addition and multiplication only. The point conclusions additionally
use agreement of pairing values. All comparisons are pointwise. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Plus Times Difference Opposite Inverse Conjugate Power Numeral
  Both EitherBit Pairing Reciprocal KernelGraph)
variable {X : Type} {Q : X → X → Prop} {e f g k : X}

structure ScalarAgreement (Q : X → X → Prop) (e f g : X) : Prop where
  plus : ∀ x y z, Plus Q e f x y z ↔ Plus Q e g x y z
  times : ∀ x y z, Times Q e f x y z ↔ Times Q e g x y z

namespace ScalarAgreement

theorem refl (Q : X → X → Prop) (e f : X) : ScalarAgreement Q e f f :=
  ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

variable (a : ScalarAgreement Q e f g)
include a

theorem symm : ScalarAgreement Q e g f :=
  ⟨fun x y z => (a.plus x y z).symm,fun x y z => (a.times x y z).symm⟩

theorem trans (b : ScalarAgreement Q e g k) : ScalarAgreement Q e f k :=
  ⟨fun x y z => (a.plus x y z).trans (b.plus x y z),
   fun x y z => (a.times x y z).trans (b.times x y z)⟩

theorem difference (x y z : X) : Difference Q e f x y z ↔ Difference Q e g x y z :=
  a.plus y z x

theorem opposite (x y : X) : Opposite Q e f x y ↔ Opposite Q e g x y :=
  exists_congr fun o => and_congr Iff.rfl (a.plus x y o)

theorem inverse (x y : X) : Inverse Q e f x y ↔ Inverse Q e g x y := a.times x y e

theorem reciprocal (x y : X) : Reciprocal Q e f x y ↔ Reciprocal Q e g x y :=
  or_congr Iff.rfl (a.inverse x y)

omit a in
private theorem test {p s t : Prop} (hs : s ↔ t) : (p ↔ s) ↔ (p ↔ t) :=
  ⟨fun h => h.trans hs,fun h => h.trans hs.symm⟩

theorem star (x y : X) : Conjugate Q e f x y ↔ Conjugate Q e g x y :=
  and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun w =>
    imp_congr Iff.rfl (test (exists_congr fun c =>
      and_congr (a.times w y c) (a.opposite e c)))))

theorem norm (x y : X) : NormGraph Q e f x y ↔ NormGraph Q e g x y :=
  exists_congr fun t => and_congr (a.star x t) (a.times t x y)

theorem power (x : X) (n : Nat) (z : X) : Power Q e f x n z ↔ Power Q e g x n z := by
  refine Nat.rec (motive:=fun m => ∀ z, Power Q e f x m z ↔ Power Q e g x m z)
    (fun _ => Iff.rfl) ?_ n z
  exact fun _ ih u => exists_congr fun w => and_congr (ih w) (a.times w x u)

theorem numeral (n : Nat) (x : X) : Numeral Q e f n x ↔ Numeral Q e g n x := by
  refine Nat.rec (motive:=fun m => ∀ x, Numeral Q e f m x ↔ Numeral Q e g m x)
    (fun _ => Iff.rfl) ?_ n x
  exact fun _ ih u => exists_congr fun w => and_congr (ih w) (a.plus w e u)

theorem both (x y z : X) : Both Q e f x y z ↔ Both Q e g x y z :=
  and_congr Iff.rfl (and_congr Iff.rfl (a.times x y z))

theorem either (x y z : X) : EitherBit Q e f x y z ↔ EitherBit Q e g x y z :=
  and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun s => exists_congr fun p =>
    and_congr (a.plus x y s) (and_congr (a.times x y p) (a.difference s p z))))

theorem idempotent (x : X) : Idempotent Q e f x ↔ Idempotent Q e g x :=
  a.times x x x

theorem stroke (x y z : X) : Stroke Q e f x y z ↔ Stroke Q e g x y z :=
  exists_congr fun t => and_congr (a.times x y t) (a.plus t z e)

theorem pins (w : Nat → X) : Pins Q e f w ↔ Pins Q e g w :=
  forall_congr' fun n => a.idempotent (w n)

theorem draw (w : Nat → X) (p : Formula) (z : X) :
    p.Draw Q e f w z ↔ p.Draw Q e g w z := by
  induction p generalizing z with
  | atom _ => exact Iff.rfl
  | nand _ _ l r =>
    exact exists_congr fun x => exists_congr fun y =>
      and_congr (l x) (and_congr (r y) (a.stroke x y z))

theorem forced (p : Formula) : Forced Q e f p ↔ Forced Q e g p :=
  forall_congr' fun w => imp_congr (a.pins w) (a.draw w p e)

end ScalarAgreement

structure FrameAgreement (Q : X → X → Prop) (e f g : X) : Prop extends ScalarAgreement Q e f g where
  pairing : ∀ x y z, Pairing Q e f x y z ↔ Pairing Q e g x y z

namespace FrameAgreement

theorem refl (Q : X → X → Prop) (e f : X) : FrameAgreement Q e f f :=
  ⟨ScalarAgreement.refl Q e f,fun _ _ _ => Iff.rfl⟩

variable (a : FrameAgreement Q e f g)
include a

theorem symm : FrameAgreement Q e g f :=
  ⟨a.toScalarAgreement.symm,fun x y z => (a.pairing x y z).symm⟩

theorem trans (b : FrameAgreement Q e g k) : FrameAgreement Q e f k :=
  ⟨a.toScalarAgreement.trans b.toScalarAgreement,
    fun x y z => (a.pairing x y z).trans (b.pairing x y z)⟩

theorem kernel (s : Bool) (x y z : X) :
    KernelGraph Q e f s x y z ↔ KernelGraph Q e g s x y z := by
  refine exists_congr fun r => exists_congr fun w => and_congr (a.pairing x y r) ?_
  cases s with
  | true => exact and_congr (a.plus e r w) (a.power w 3 z)
  | false =>
    exact and_congr (a.difference e r w)
      (exists_congr fun d => and_congr (a.power w 3 d) (a.reciprocal d z))

theorem signedForm (s : Bool) (x y z : X) :
    SignedForm Q e f s x y z ↔ SignedForm Q e g s x y z := by
  refine exists_congr fun r => and_congr (a.pairing x y r) ?_
  cases s with
  | true => exact a.plus e r z
  | false => exact a.difference e r z

theorem denominator (s : Bool) (x y z : X) :
    Denominator Q e f s x y z ↔ Denominator Q e g s x y z :=
  exists_congr fun u => and_congr (a.signedForm s x x u)
    (exists_congr fun v => and_congr (a.signedForm s y y v) (a.times u v z))

theorem domain (s : Bool) (x y : X) :
    MetricDomain Q e f s x y ↔ MetricDomain Q e g s x y :=
  exists_congr fun d => and_congr (a.denominator s x y d) Iff.rfl

theorem metric (s : Bool) (x y q t : X) :
    Metric Q e f s x y q t ↔ Metric Q e g s x y q t :=
  exists_congr fun d => and_congr (a.denominator s x y d)
    (exists_congr fun r => and_congr (a.inverse d r)
    (exists_congr fun u => and_congr (a.signedForm s x y u)
    (exists_congr fun v => and_congr (a.star u v)
    (exists_congr fun c => and_congr (a.times u v c)
      (and_congr (a.times c r t) (a.difference e t q))))))

theorem quadrance (s : Bool) (x y q : X) :
    Quadrance Q e f s x y q ↔ Quadrance Q e g s x y q :=
  exists_congr fun t => a.metric s x y q t

theorem spread (s : Bool) (x y t : X) :
    Spread Q e f s x y t ↔ Spread Q e g s x y t :=
  exists_congr fun q => a.metric s x y q t

theorem phase (i x y : X) : PhaseTurn Q e f i x y ↔ PhaseTurn Q e g i x y :=
  forall_congr' fun z => forall_congr' fun u => forall_congr' fun v =>
    imp_congr (a.pairing x z u) (imp_congr (a.pairing y z v) (a.times i u v))

private theorem move {S : X → X → Prop} (h : PairAction Q e f S) : PairAction Q e g S :=
  ⟨h.total,h.onto,h.respects,fun hx hy z =>
    (a.pairing _ _ z).symm.trans ((h.pairing hx hy z).trans (a.pairing _ _ z))⟩

theorem action (S : X → X → Prop) : PairAction Q e f S ↔ PairAction Q e g S :=
  ⟨a.move,a.symm.move⟩

theorem invariant (S : X → X → Prop) : PairInvariant Q e f S ↔ PairInvariant Q e g S :=
  ⟨fun h T g => h T (a.symm.move g),fun h T g => h T (a.move g)⟩

theorem central (S : X → X → Prop) : Central Q e f S ↔ Central Q e g S :=
  and_congr (a.action S) (a.invariant S)

theorem selected (S : X → X → Prop) : SelectedMotion Q e f S ↔ SelectedMotion Q e g S :=
  and_congr (a.central S) Iff.rfl

theorem presents (i : X) (S : X → X → Prop) :
    PresentsPhase Q e f i S ↔ PresentsPhase Q e g i S :=
  ⟨fun h x y => (h x y).trans (a.phase i x y),fun h x y => (h x y).trans (a.phase i x y).symm⟩

end FrameAgreement

#print axioms ScalarAgreement
#print axioms ScalarAgreement.star
#print axioms ScalarAgreement.power
#print axioms ScalarAgreement.numeral
#print axioms ScalarAgreement.both
#print axioms ScalarAgreement.either
#print axioms ScalarAgreement.forced
#print axioms FrameAgreement
#print axioms FrameAgreement.kernel
#print axioms FrameAgreement.domain
#print axioms FrameAgreement.metric
#print axioms FrameAgreement.quadrance
#print axioms FrameAgreement.spread
#print axioms FrameAgreement.phase
#print axioms FrameAgreement.selected
#print axioms FrameAgreement.presents
end Concise.NativeIncidenceDiagram.LocalBook.Profile
