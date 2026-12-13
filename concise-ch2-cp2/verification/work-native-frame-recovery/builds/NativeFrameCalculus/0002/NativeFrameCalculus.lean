import NativeFrameProjectivePair
import NativeFrameProjective

/-! Direct construction from a pointed incidence table. The definitions
use rays, compatible sums and dilations. They never quantify over a
second frame direction, a field, a pairing, or a metric. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}


namespace Projective

abbrev plus := @ProjectivePlus X
abbrev times := @ProjectiveTimes X
abbrev pairing := @ProjectivePairing X

def minus (Q : X → X → Prop) (e x y z : X) := plus Q e y z x

def opposite (Q : X → X → Prop) (e x y : X) :=
  ∃ o, Origin Q o ∧ plus Q e x y o

def star (Q : X → X → Prop) (e x y : X) :=
  Radial Q e x ∧ Radial Q e y ∧ ∀ w, Radial Q e w →
    (Q w x ↔ ∃ c, times Q e w y c ∧ opposite Q e e c)

def inverse (Q : X → X → Prop) (e x y : X) := times Q e x y e

def power (Q : X → X → Prop) (e x : X) (n : Nat) (z : X) : Prop :=
  Nat.rec (motive:=fun _ => X → Prop) (fun a => Radial Q e x ∧ a=e)
    (fun _ prev b => ∃ a, prev a ∧ times Q e a x b) n z

def bit (Q : X → X → Prop) (e x : X) := times Q e x x x

def both (Q : X → X → Prop) (e x y z : X) :=
  bit Q e x ∧ bit Q e y ∧ times Q e x y z

def either (Q : X → X → Prop) (e x y z : X) :=
  bit Q e x ∧ bit Q e y ∧ ∃ a b, plus Q e x y a ∧ times Q e x y b ∧ minus Q e a b z

def form (Q : X → X → Prop) (e : X) (s : Bool) (x y z : X) :=
  ∃ a, pairing Q e x y a ∧ (if s then plus Q e e a z else minus Q e e a z)

def denom (Q : X → X → Prop) (e : X) (s : Bool) (x y z : X) :=
  ∃ a, form Q e s x x a ∧ ∃ b, form Q e s y y b ∧ times Q e a b z

def domain (Q : X → X → Prop) (e : X) (s : Bool) (x y : X) :=
  ∃ d, denom Q e s x y d ∧ ¬ Origin Q d

def metric (Q : X → X → Prop) (e : X) (s : Bool) (x y q t : X) :=
  ∃ d, denom Q e s x y d ∧ ∃ r, inverse Q e d r ∧
    ∃ a, form Q e s x y a ∧ ∃ b, star Q e a b ∧
      ∃ c, times Q e a b c ∧ times Q e c r t ∧ minus Q e e t q

def quadrance (Q : X → X → Prop) (e : X) (s : Bool) (x y q : X) :=
  ∃ t, metric Q e s x y q t

def spread (Q : X → X → Prop) (e : X) (s : Bool) (x y t : X) :=
  ∃ q, metric Q e s x y q t

def kernel (Q : X → X → Prop) (e : X) (s : Bool) (x y z : X) :=
  ∃ a, form Q e s x y a ∧
    (if s then power Q e a 3 z else ∃ d, power Q e a 3 d ∧
      ((Origin Q d ∧ Origin Q z) ∨ inverse Q e d z))

variable (h : Three Q e f i)
include h

theorem minus_iff (x y z : X) : minus Q e x y z ↔ Difference Q e f x y z :=
  projective_plus h y z x

theorem opposite_iff (x y : X) : opposite Q e x y ↔ Opposite Q e f x y :=
  exists_congr fun z => and_congr Iff.rfl (projective_plus h x y z)

theorem star_iff (x y : X) : star Q e x y ↔ Conjugate Q e f x y :=
  and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun w => imp_congr Iff.rfl
    (let v : (∃ c, times Q e w y c ∧ opposite Q e e c) ↔
        (∃ c, Times Q e f w y c ∧ Opposite Q e f e c) :=
        exists_congr fun c => and_congr (projective_times h w y c) (opposite_iff h e c)
     ⟨fun a => a.trans v,fun a => a.trans v.symm⟩)))

theorem inverse_iff (x y : X) : inverse Q e x y ↔ Inverse Q e f x y :=
  projective_times h x y e

theorem inverse_laws (rx : Radial Q e x) :
    ¬ Origin Q x ↔ ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧
      inverse Q e x y ∧ inverse Q e y x ∧
      (∀ z, inverse Q e x z ∨ inverse Q e z x → z=y) ∧
      ∀ b c d, times Q e y b c → times Q e x c d → b=d := by
  refine Iff.symm (Iff.trans ?_ (h.inverse x rx).symm)
  exact exists_congr fun y => and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr (inverse_iff h x y) (and_congr (inverse_iff h y x)
      (and_congr (forall_congr' fun z => imp_congr
        (or_congr (inverse_iff h x z) (inverse_iff h z x)) Iff.rfl)
        (forall_congr' fun b => forall_congr' fun c => forall_congr' fun d =>
          imp_congr (projective_times h y b c) (imp_congr (projective_times h x c d) Iff.rfl))))))

theorem power_iff (x : X) (n : Nat) (z : X) : power Q e x n z ↔ Power Q e f x n z := by
  refine Nat.rec (motive:=fun k => ∀ z, power Q e x k z ↔ Power Q e f x k z)
    (fun _ => Iff.rfl) ?_ n z
  exact fun _ ih u => exists_congr fun w => and_congr (ih w) (projective_times h w x u)

theorem bit_iff (x : X) : bit Q e x ↔ Bit Q e x :=
  (projective_times h x x x).trans (h.idempotent_iff x)

theorem both_iff (x y z : X) : both Q e x y z ↔ Both Q e f x y z :=
  and_congr (bit_iff h x) (and_congr (bit_iff h y) (projective_times h x y z))

theorem either_iff (x y z : X) : either Q e x y z ↔ EitherBit Q e f x y z :=
  and_congr (bit_iff h x) (and_congr (bit_iff h y)
    (exists_congr fun a => exists_congr fun b => and_congr (projective_plus h x y a)
      (and_congr (projective_times h x y b) (minus_iff h a b z))))

theorem form_iff (s : Bool) (x y z : X) : form Q e s x y z ↔ SignedForm Q e f s x y z := by
  refine exists_congr fun a => and_congr (projective_pairing h x y a) ?_
  cases s
  · exact minus_iff h e a z
  · exact projective_plus h e a z

theorem denom_iff (s : Bool) (x y z : X) : denom Q e s x y z ↔ Denominator Q e f s x y z :=
  exists_congr fun a => and_congr (form_iff h s x x a)
    (exists_congr fun b => and_congr (form_iff h s y y b) (projective_times h a b z))

theorem domain_iff (s : Bool) (x y : X) : domain Q e s x y ↔ MetricDomain Q e f s x y :=
  exists_congr fun d => and_congr (denom_iff h s x y d) Iff.rfl

theorem metric_iff (s : Bool) (x y q t : X) : metric Q e s x y q t ↔ Metric Q e f s x y q t :=
  exists_congr fun d => and_congr (denom_iff h s x y d)
    (exists_congr fun r => and_congr (inverse_iff h d r)
    (exists_congr fun u => and_congr (form_iff h s x y u)
    (exists_congr fun v => and_congr (star_iff h u v)
    (exists_congr fun c => and_congr (projective_times h u v c)
      (and_congr (projective_times h c r t) (minus_iff h e t q))))))

theorem quadrance_iff (s : Bool) (x y q : X) : quadrance Q e s x y q ↔ Quadrance Q e f s x y q :=
  exists_congr fun t => metric_iff h s x y q t

theorem spread_iff (s : Bool) (x y t : X) : spread Q e s x y t ↔ Spread Q e f s x y t :=
  exists_congr fun q => metric_iff h s x y q t

theorem kernel_iff (s : Bool) (x y z : X) : kernel Q e s x y z ↔ KernelGraph Q e f s x y z := by
  apply Iff.trans (exists_congr (fun a => and_congr (form_iff h s x y a) (Iff.rfl (a:=
    if s then power Q e a 3 z else ∃ d, power Q e a 3 d ∧
      ((Origin Q d ∧ Origin Q z) ∨ inverse Q e d z)))))
  constructor
  · rintro ⟨a,⟨b,p,g⟩,m⟩
    refine ⟨b,a,p,?_⟩
    cases s
    · exact ⟨g, (exists_congr fun d => and_congr (power_iff h a 3 d)
        (or_congr Iff.rfl (inverse_iff h d z))).mp m⟩
    · exact ⟨g,(power_iff h a 3 z).mp m⟩
  · rintro ⟨b,a,p,g⟩
    refine ⟨a,⟨b,p,?_⟩,?_⟩
    · cases s <;> exact g.1
    · cases s
      · exact (exists_congr fun d => and_congr (power_iff h a 3 d)
          (or_congr Iff.rfl (inverse_iff h d z))).mpr g.2
      · exact (power_iff h a 3 z).mpr g.2

#print axioms inverse_laws
#print axioms power_iff
#print axioms both_iff
#print axioms either_iff
#print axioms metric_iff
#print axioms kernel_iff
end Projective
end Concise.NativeIncidenceDiagram.LocalBook.Profile
