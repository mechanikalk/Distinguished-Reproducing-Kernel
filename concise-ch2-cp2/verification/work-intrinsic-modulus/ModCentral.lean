import ModFinite

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.Modulus
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms PhaseGrowth
variable {F : Type} [Fld F]

theorem scalar_read (c : F) (x y : P3 F) : hh (act c x) y = c*hh x y := by
  fring [hh,act,sm]

theorem scalar_skew {c : F} (sk : c† = -c) (x y : P3 F) :
    hh (act c x) y = -hh x (act c y) := by
  have right : hh x (act c y) = c†*hh x y := by fring [hh,act,sm]
  rw [scalar_read,right,sk,neg_mul,neg_neg]

/-- The test is exact even for the zero operator. -/
theorem finite_iff (J : P3 F → P3 F) :
    FiniteTest J ↔ Boosts F ∧ ∃ c : F, c† = -c ∧ ∀ x, J x = act c x := by
  constructor
  · intro t
    refine ⟨?_,finite_scalar t⟩
    intro v
    obtain ⟨B,g,self,keep,_⟩ := t.2 v
    exact ⟨B,g,self,keep⟩
  rintro ⟨b,c,sk,all⟩
  constructor
  · intro x
    rw [all,all,← scalar_skew sk,time_read]
  intro v
  obtain ⟨B,g,self,keep⟩ := b v
  refine ⟨B,g,self,keep,?_⟩
  intro x
  rw [all,all,← time_read,← time_read (B (act c x)),self,scalar_read,scalar_read,self]

theorem finite_skew {J : P3 F → P3 F} (t : FiniteTest J) :
    (∀ x y, hh (J x) y = -hh x (J y)) ∧
    (∀ v x, J (boost v x) = boost v (J x)) ∧
    ∃ d : Pt F → Pt F, (∀ v x, compact (d v) x = J (boost v x)) ∧
      ∀ v w x, compact (d v) (boost w x) = boost v (compact (d w) x) := by
  obtain ⟨c,sk,all⟩ := finite_scalar t
  exact ⟨fun x y => by rw [all,all,scalar_skew sk],
    fun v x => by rw [all,all,commute],sm c,
    fun v x => (dual_rotation sk v x).trans (all _).symm,shift sk⟩

/-- A nonzero solution of the one-coordinate tests forces complexification.
    The field laws alone need not supply such a solution. -/
theorem finite_selection (F : Type) [Fld F] :
    ComplexOverFixed F ↔ ∃ J : P3 F → P3 F, FiniteTest J ∧ ∃ x, J x ≠ (𝟘,po) := by
  constructor
  · intro sel
    obtain ⟨b,r⟩ := (boost_selection F).mp sel
    obtain ⟨i,sq⟩ := (four_phase F).mp (four_of_return ((boosts_iff F).mp b) r)
    refine ⟨act i,(finite_iff _).mpr ⟨b,i,forced_skew sq,fun _ => rfl⟩,(𝟙,po),?_⟩
    intro eq
    have z : i*𝟙 = 𝟘 := congrArg Prod.fst eq
    rw [mul1] at z
    exact neg_one_ne_zero (sq.symm.trans (by rw [z,zero_mul]))
  rintro ⟨J,t,x,nz⟩
  obtain ⟨b,c,sk,all⟩ := (finite_iff _).mp t
  have moved : c† ≠ c := by
    intro same
    have z := skew_zero (same.symm.trans sk)
    apply nz
    rw [all,z]
    exact Prod.ext (zero_mul _) (Prod.ext (zero_mul _) (zero_mul _))
  have st := (boosts_iff F).mp b
  exact from_four st ((four_phase F).mpr (skew_unit ((stable_iff F).mp st) ⟨c,moved⟩))

#print axioms scalar_read
#print axioms scalar_skew
#print axioms finite_iff
#print axioms finite_skew
#print axioms finite_selection
end Concise.FieldModel.Modulus
