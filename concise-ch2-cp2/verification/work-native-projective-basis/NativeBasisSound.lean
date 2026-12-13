import NativeBasisSoundRules

/-! Every successful finite evaluation agrees with the cross-product
description. There is no approximation, convergence or completion premise. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
variable {X : Type} {Q : X → X → Prop} {e f i x : X}

theorem sound (h : Basic Q e f i) {C : GaussianCode} (g : PointEncoded Q e f i C x) :
    CodeView Q e f i C x := by
  obtain ⟨t,check,point⟩ := g
  induction t generalizing C x with
  | zero => exact Sound.zero h check point
  | one => exact (show x=e from point).symm ▸ Sound.one h check
  | imag => exact (show x=i from point).symm ▸ Sound.imag h check
  | neg t ih =>
    obtain ⟨_,a,b⟩ := check
    obtain ⟨_,u,v⟩ := point
    exact Sound.neg h (ih a u) b v
  | add t s ih jh =>
    obtain ⟨_,_,a,b,c⟩ := check
    obtain ⟨_,u,_,v,w⟩ := point
    exact Sound.add h (ih a u) (jh b v) c w
  | mul t s ih jh =>
    obtain ⟨_,_,a,b,c⟩ := check
    obtain ⟨_,u,_,v,w⟩ := point
    exact Sound.mul h (ih a u) (jh b v) c w
  | inv t ih =>
    obtain ⟨_,a,b⟩ := check
    obtain ⟨_,u,v⟩ := point
    exact Sound.inv h (ih a u) b v

#print axioms sound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
