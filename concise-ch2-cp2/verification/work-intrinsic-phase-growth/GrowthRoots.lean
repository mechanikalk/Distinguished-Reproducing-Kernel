import SixOrbit

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld

/-- A fixed normalizing factor for each lifted scalar suffices to
    recover fixed square roots of every scalar norm. -/
theorem fixed_norm_iff_one (F : Type) [Fld F] :
    (∀ z : F, ∃ b : F, b† = b ∧ b*b = z*z†) ↔
    (∀ z : F, ∃ a : F, a† = a ∧ a*a*(𝟙 + z*z†) = 𝟙) := by
  constructor
  · intro roots z
    obtain ⟨c,hc⟩ : ∃ c : F, c*c† = 𝟙*𝟙† + z*z† := Fld.pyth 𝟙 z
    obtain ⟨b,hb,p⟩ := roots c
    have nz : b ≠ 𝟘 := by
      intro h
      have bad := (p.trans hc).symm
      rw [h,zero_mul] at bad
      exact Fld.one_ne_zero (Fld.aniso 𝟙 z bad).1
    have div := mulI nz
    refine ⟨Fld.inv b,self_conj_inv hb div,?_⟩
    rw [cj1,mul1] at hc
    calc
      _ = Fld.inv b * Fld.inv b * (b*b) := by rw [p,hc]
      _ = (b * Fld.inv b) * (b * Fld.inv b) := by fring
      _ = 𝟙 := by rw [div,mul1]
  intro normalize z
  let w := z*z†
  have hw : w† = w := by unfold w; fring
  rcases Fld.dec w 𝟘 with zero|nz
  · exact ⟨𝟘,cj0,(zero_mul _).trans zero.symm⟩
  let k : F := Fld.inv (two*w)
  have div : two*w*k = 𝟙 := mulI (mul_ne two_ne nz)
  have hk := self_conj_inv (by rw [cjM,hw]; fring [two]) div
  let b := (w + -𝟙)*k
  let u := 𝟙 + -b
  have hb : b† = b := by unfold b; rw [cjM,cjA,cjN,cj1,hw,hk]
  have hu : u† = u := by unfold u; rw [cjA,cjN,cj1,hb]
  have step : two*w*b = w + -𝟙 := by
    calc
      _ = (two*w*k)*(w + -𝟙) := by unfold b; fring
      _ = w + -𝟙 := by rw [div,one_mul]
  have identity : w*(u*u) = 𝟙 + z*b*(z*b)† := by
    calc
      w*(u*u) = w + -(two*w*b) + w*(b*b) := by unfold u; fring [two]
      _ = 𝟙 + z*b*(z*b)† := by rw [step,cjM,hb]; unfold w; fring
  obtain ⟨a,ha,norm⟩ := normalize (z*b)
  refine ⟨w*u*a,by rw [cjM,cjM,hw,hu,ha],?_⟩
  calc
    _ = w * (a*a*(w*(u*u))) := by fring
    _ = z*z† := by rw [identity,norm,mul1]

variable {F : Type} [Fld F]

/-- Normalize a nonzero skew difference to produce a square root of -1. -/
theorem skew_unit (norms : ∀ z : F, ∃ b : F, b† = b ∧ b*b = z*z†)
    (moved : ∃ z : F, z† ≠ z) : ∃ i : F, i*i = -𝟙 := by
  obtain ⟨z,hz⟩ := moved
  let d := z + -z†
  have sk : d† = -d := by unfold d; fring
  have nd : d ≠ 𝟘 := fun h => hz (neg_inj (neg_unique h))
  obtain ⟨b,_,p⟩ := norms d
  have nb : b ≠ 𝟘 := by
    intro h
    exact mul_ne nd (cj_ne nd) (p.symm.trans (by rw [h,zero_mul]))
  have eq : d*d = -(b*b) := by rw [p,sk,mul_neg,neg_neg]
  refine ⟨d*Fld.inv b,?_⟩
  calc
    _ = d*d*(Fld.inv b * Fld.inv b) := by fring
    _ = -((b*Fld.inv b)*(b*Fld.inv b)) := by rw [eq]; fring
    _ = -𝟙 := by rw [mulI nb,mul1]

#print axioms fixed_norm_iff_one
#print axioms skew_unit
end Concise.FieldModel.PhaseGrowth
