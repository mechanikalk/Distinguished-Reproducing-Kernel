import GrowthCells

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Modulus
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms PhaseGrowth
variable {F X : Type} [Fld F]

/-- Every norm-one scalar is the square of a norm-one scalar. -/
def PhaseRoots (F : Type) [Fld F] : Prop :=
  ∀ u : F, u*u† = 𝟙 → ∃ b : F, b*b† = 𝟙 ∧ b*b = u

/-- Apply phase bisection to z/z†. Multiplying z by the inverse
    of that half phase removes the skew part without changing the norm. -/
theorem spin_norms (roots : PhaseRoots F) (z : F) :
    ∃ t : F, t† = t ∧ t*t = z*z† := by
  rcases Fld.dec z 𝟘 with eq|nz
  · exact ⟨𝟘,cj0,by rw [eq,zero_mul,zero_mul]⟩
  let u := z * Fld.inv z†
  have uz : u*z† = z := by
    unfold u
    rw [mulA,mulC (Fld.inv z†),mulI (cj_ne nz),mul1]
  have uz' : u†*z = z† := by
    have t := congrArg Fld.conj uz
    rw [cjM,cjJ] at t
    exact t
  have unit : u*u† = 𝟙 := by
    apply mul_cancel nz
    calc
      _ = u*(u†*z) := by fring
      _ = _ := by rw [uz',uz,mul1]
  obtain ⟨b,bb,sq⟩ := roots u unit
  have eq : z†*b = z*b† := by
    calc
      _ = z†*b*(b*b†) := by rw [bb,mul1]
      _ = ((b*b)*z†)*b† := by fring
      _ = _ := by rw [sq,uz]
  refine ⟨z*b†,by rw [cjM,cjJ,eq],?_⟩
  calc
    _ = z*b†*(z†*b) := by rw [eq]
    _ = z*z†*(b*b†) := by fring
    _ = _ := by rw [bb,mul1]

/-- Away from -1, normalizing the chord 1+u gives a half phase.
    The exceptional phase supplies the skew unit in the reverse direction. -/
theorem spin_phases (norms : ∀ z : F, ∃ t : F, t† = t ∧ t*t = z*z†)
    {i : F} (ii : i*i = -𝟙) : PhaseRoots F := by
  intro u unit
  rcases Fld.dec (𝟙+u) 𝟘 with z|nz
  · exact ⟨i,by rw [forced_skew ii,mul_neg,ii,neg_neg],ii.trans (neg_unique z).symm⟩
  let v := 𝟙 + u
  obtain ⟨t,ft,sq⟩ := norms v
  have nt : t ≠ 𝟘 := by
    intro p
    exact mul_ne nz (cj_ne nz) (sq.symm.trans (by rw [p,zero_mul]))
  let k := Fld.inv t
  have tk : t*k = 𝟙 := mulI nt
  have fk := self_conj_inv ft tk
  have chord : u*v† = v := by
    unfold v
    rw [cjA,cj1,mulD,mul1,unit,addC]
  have norm : v*k*(v*k)† = 𝟙 := by
    calc
      _ = v*v†*(k*k) := by rw [cjM,fk]; fring
      _ = (t*k)*(t*k) := by rw [← sq]; fring
      _ = 𝟙 := by rw [tk,mul1]
  refine ⟨v*k,norm,?_⟩
  calc
    _ = v*k*((u*v†)*k) := by rw [chord]
    _ = u*(v*k*(v*k)†) := by rw [cjM,fk]; fring
    _ = u := by rw [norm,mul1]

theorem phase_roots_iff (F : Type) [Fld F] : PhaseRoots F ↔ ComplexOverFixed F := by
  constructor
  · intro roots
    obtain ⟨i,_,ii⟩ := roots (-𝟙) (by fring)
    exact from_four ((stable_iff F).mpr (spin_norms roots)) ((four_phase F).mpr ⟨i,ii⟩)
  rintro ⟨E,inst,real,f,iso⟩
  obtain ⟨st,four⟩ := from_coordinates real iso
  obtain ⟨i,ii⟩ := (four_phase F).mp four
  exact spin_phases ((stable_iff F).mp st) ii

#print axioms PhaseRoots
#print axioms spin_norms
#print axioms spin_phases
#print axioms phase_roots_iff
end Concise.FieldModel.Modulus
