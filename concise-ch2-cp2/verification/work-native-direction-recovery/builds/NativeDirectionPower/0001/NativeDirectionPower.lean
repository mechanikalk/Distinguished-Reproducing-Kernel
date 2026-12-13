import NativeDirectionRead

/-! Concatenating and repeating unit-step paths gives the two exponent
laws. These implications do not require uniqueness of the paths or
their outputs. Excluding a return to zero gives the reverse tests. -/
set_option genInjectivity false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open Projective (exponent exponent_induction plus times)
variable {X : Type} {Q : X → X → Prop} {e f i x u v w r s t : X}

theorem add_paths (h : RingLaws Q e) (a : exponent Q e x u r) (b : exponent Q e x v s)
    (sum : plus Q e u v w) (mul : times Q e r s t) : exponent Q e x w t := by
  refine exponent_induction b (fun v s => ∀ w t, plus Q e u v w → times Q e r s t →
    exponent Q e x w t) ?_ ?_ w t sum mul
  · intro o ho w t uw rt
    obtain ⟨_,_,_,one⟩ := h.plus _ _ uw.1 uw.2.1
    obtain ⟨_,_,_,prod⟩ := h.times _ _ rt.1 h.one
    have eu := (one _ (h.identities _ _ ho uw.1).1).trans (one _ uw).symm
    have er := (prod _ (h.identities _ _ ho rt.1).2.1).trans (prod _ rt).symm
    exact eu ▸ er ▸ a
  · intro j k y z _ ih inc step w t uw rt
    obtain ⟨_,_,uj,_⟩ := h.plus _ _ uw.1 inc.1
    obtain ⟨_,_,ry,_⟩ := h.times _ _ rt.1 step.1
    have next := (h.plus_assoc _ _ _ _ _ _ uw.1 inc.1 h.one uj inc).mpr uw
    have full := (h.times_assoc _ _ _ _ _ _ rt.1 step.1 a.1 ry step).mpr rt
    exact ⟨a.1,(ih _ _ uj ry).2.next next full⟩

theorem multiply_paths (h : RingLaws Q e) (a : exponent Q e x u r) (b : exponent Q e r v s)
    (mul : times Q e u v w) : exponent Q e x w s := by
  refine exponent_induction b (fun v s => ∀ w, times Q e u v w → exponent Q e x w s)
    ?_ ?_ w mul
  · intro o ho w uw
    obtain ⟨_,_,_,one⟩ := h.times _ _ uw.1 uw.2.1
    have eq := (one _ (h.identities _ _ ho uw.1).2.2).trans (one _ uw).symm
    exact ⟨a.1,.zero (eq ▸ ho)⟩
  · intro j k y z _ ih inc step w uw
    obtain ⟨_,ho,_⟩ := h.zero
    obtain ⟨_,_,uj,_⟩ := h.times _ _ uw.1 inc.1
    have sum := (h.distributive _ _ _ _ _ _ _ uw.1 inc.1 h.one inc uj
      (h.identities _ _ ho uw.1).2.1).mp uw
    exact add_paths h (ih _ uj) a sum step

variable (p : ReciprocalPanel Q e f i)
include p

theorem power_add (a : exponent Q e x u r) (b : exponent Q e x v s)
    (sum : plus Q e u v w) (mul : times Q e r s t) : exponent Q e x w t :=
  add_paths p.ring a b sum mul

theorem power_mul (a : exponent Q e x u r) (b : exponent Q e r v s)
    (mul : times Q e u v w) : exponent Q e x w s :=
  multiply_paths p.ring a b mul

theorem power_add_iff (fresh : NoReturn Q e) (a : exponent Q e x u r) (b : exponent Q e x v s)
    (sum : plus Q e u v w) (t : X) : exponent Q e x w t ↔ times Q e r s t := by
  refine ⟨fun g => ?_,power_add p a b sum⟩
  obtain ⟨_,_,_,one⟩ := p.exponent_value fresh a.1 g.2.mark
  have axis {v z : X} (k : exponent Q e x v z) : NativeIncidencePlane.Radial Q e z :=
    exponent_induction k (fun _ z => NativeIncidencePlane.Radial Q e z)
      (fun _ _ => p.ring.one) (fun _ _ _ _ _ _ _ step => step.2.2.1)
  obtain ⟨_,_,mul,_⟩ := p.ring.times _ _ (axis a) (axis b)
  exact ((one _ (power_add p a b sum mul)).trans (one _ g).symm) ▸ mul

theorem power_mul_iff (fresh : NoReturn Q e) (a : exponent Q e x u r)
    (mv : Projective.Mark Q e v) (mul : times Q e u v w) (s : X) :
    exponent Q e x w s ↔ exponent Q e r v s := by
  refine ⟨fun g => ?_,fun b => power_mul p a b mul⟩
  obtain ⟨_,_,_,one⟩ := p.exponent_value fresh a.1 g.2.mark
  obtain ⟨_,rr,_,eq⟩ := p.exponent_value fresh a.1 a.2.mark
  obtain ⟨_,_,b⟩ := p.exponent_exists ((eq _ a).symm ▸ rr : NativeIncidencePlane.Radial Q e r) mv
  exact ((one _ (power_mul p a b mul)).trans (one _ g).symm) ▸ b

#print axioms add_paths
#print axioms multiply_paths
#print axioms power_add
#print axioms power_mul
#print axioms power_add_iff
#print axioms power_mul_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
