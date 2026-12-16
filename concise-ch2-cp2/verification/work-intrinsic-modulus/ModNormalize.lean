import ModCentral

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.Modulus
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms PhaseGrowth
variable {F : Type} [Fld F]

/-- Normalize the actual nonzero solution by a self-adjoint scale.
    No change to a different skew line is needed. -/
theorem finite_normalize {J : P3 F → P3 F} (t : FiniteTest J)
    (nz : ∃ x, J x ≠ (𝟘,po)) :
    ∃ r i : F, r† = r ∧ r ≠ 𝟘 ∧ i*i = -𝟙 ∧ i† = -i ∧
      (∀ x, J x = act r (act i x)) ∧ FiniteTest (act i) ∧
      CycleForms.Compatible (sm i) ∧
      (∀ v x, compact (sm i v) x = act i (boost v x)) ∧
      ∀ x, act i (act i x) = act (-𝟙) x := by
  obtain ⟨b,c,sk,all⟩ := (finite_iff J).mp t
  obtain ⟨x,n⟩ := nz
  have nc : c ≠ 𝟘 := by
    intro z
    apply n
    rw [all,z]
    exact Prod.ext (zero_mul _) (Prod.ext (zero_mul _) (zero_mul _))
  obtain ⟨r,fr,p⟩ := (stable_iff F).mp ((boosts_iff F).mp b) c
  have nr : r ≠ 𝟘 := fun z => mul_ne nc (cj_ne nc) (p.symm.trans (by rw [z,zero_mul]))
  let i := c*Fld.inv r
  have ri : r*i=c := by unfold i; rw [mul_left_comm,mulI nr,mul1]
  have sq : i*i = -𝟙 := by
    apply mul_cancel (mul_ne nr nr)
    calc
      _ = (r*i)*(r*i) := by fring
      _ = r*r * -𝟙 := by rw [ri,p,sk]; fring
  have si := forced_skew sq
  refine ⟨r,i,fr,nr,sq,si,?_,(finite_iff _).mpr ⟨b,i,si,fun _ => rfl⟩,
    (exact_iff _).mpr ⟨i,sq,si,fun _ => rfl⟩,dual_rotation si,fun x => by rw [act_twice,sq]⟩
  intro y
  rw [all,← ri]
  exact Prod.ext (mulA _ _ _) (Prod.ext (mulA _ _ _) (mulA _ _ _))

#print axioms finite_normalize
end Concise.FieldModel.Modulus
