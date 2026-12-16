import OrderedEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Concise.FieldModel.PositiveArea
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open CycleForms AngularRead PhaseGrowth
variable {F : Type} [Fld F] {a b c d i t x y : F} {A : (Pt F → F) → F}

theorem positive_area_samples (pos : Design.Positive A) :
    Sampled (fun _ => True) (fun f => A (fun v => f v.1)) := by
  intro P point add mul
  exact pos (fun B => P (fun f => B (fun v => f v.1)))
    (fun x => point x.1 True.intro) (fun _ _ p q => add _ _ p q)
    (fun c _ p => mul (c*c†) (by fring) _ p)

/-- The second moment at the first mark and its conjugate are
    obtained from the original chart average. No angular rule is used. -/
theorem positive_area_moments (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) :
    A (fun v => v.1*v.1)=𝟘 ∧ A (fun v => v.1†*v.1†)=𝟘 ∧
      three*A (fun v => v.1†*v.1)=𝟙 := by
  have lin := (Design.on_projective pos).linear
  have chart := (Design.chart_iff pos).mp law
  have sample := positive_area_samples pos
  have imag : A (fun v => v.1†*v.1†)=𝟘 := by
    have val := Design.second_image lin chart po
    apply mul_cancel six_ne
    calc
      _ = A (fun v => six*(v.1†*v.1†)) :=
        (lin.smul six (fun z => z.2.1†*z.2.1†)).symm
      _ = A (fun v => Hs po (up v)) := by
        apply Design.respects pos
        intro v
        rw [Design.second_sample]
        fring [kk,hh,po,up,cu]
      _ = _ := val.trans (by fring [po])
  have real : A (fun v => v.1*v.1)=𝟘 := by
    calc
      _ = A (fun v => (v.1†*v.1†)†) := by
        apply Design.respects pos
        intro v
        rw [cjM,cjJ]
      _ = _ := (AngularRead.star sample (fun z => z†*z†)).trans (by rw [imag,cj0])
  refine ⟨real,imag,?_⟩
  have mixed := (pencil_moments lin ((lift_chart_iff lin).mp chart)).1
  apply mul_cancel two_ne
  calc
    _ = six*A (fun v => v.1†*v.1) := (mulA _ _ _).symm
    _ = two := by
      refine Eq.trans ?_ mixed
      apply congrArg (fun z : F => six*z)
      apply Design.respects pos
      intro v
      dsimp only [up]
      fring
    _ = _ := (mul1 _).symm

def positive_area_reading (a z : F) := a†*z + a*z†

theorem positive_area_fixed (a z : F) :
    (positive_area_reading a z)†=positive_area_reading a z := by
  fring [positive_area_reading]

/-- The scaling is the coefficient of the linear term in the cubic. -/
def positive_area_gram (A : (Pt F → F) → F) (a b : F) :=
  three*A (fun v => positive_area_reading a v.1 * positive_area_reading b v.1)

theorem positive_area_pair (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) (a b : F) :
    positive_area_gram A a b=a†*b + a*b† := by
  let L := fun f : F → F => A (fun v => f v.1)
  have m : Sampled (fun _ => True) L := positive_area_samples pos
  have val : L (fun z => z*z)=𝟘 ∧ L (fun z => z†*z†)=𝟘 ∧
      three*L (fun z => z†*z)=𝟙 := positive_area_moments pos law
  obtain ⟨z0,s0,t⟩ := val
  calc
    _ = three*L (fun z =>
        (a†*b†)*(z*z) + (a*b)*(z†*z†) + (a†*b + a*b†)*(z†*z)) := by
      apply congrArg (fun u : F => three*u)
      apply Design.respects pos
      intro v
      dsimp only [positive_area_reading]
      fring
    _ = three*((a†*b†)*L (fun z => z*z) + (a*b)*L (fun z => z†*z†) +
         (a†*b + a*b†)*L (fun z => z†*z)) := by
      have lin (r s t : F) (f g h : F → F) :
          L (fun z => r*f z + s*g z + t*h z) = r*L f + s*L g + t*L h := by
        refine (AngularRead.plus m (fun z => r*f z + s*g z) (fun z => t*h z)).trans ?_
        rw [AngularRead.plus m (fun z => r*f z) (fun z => s*g z),AngularRead.scale m r f,
          AngularRead.scale m s g,AngularRead.scale m t h]
      exact congrArg (fun u : F => three*u)
        (lin _ _ _ (fun z => z*z) (fun z => z†*z†) (fun z => z†*z))
    _ = _ := by
      rw [z0,s0,mul_zero,mul_zero,zero_add,zero_add,mul_left_comm,t,mul1]

#print axioms positive_area_samples
#print axioms positive_area_moments
#print axioms positive_area_reading
#print axioms positive_area_fixed
#print axioms positive_area_gram
#print axioms positive_area_pair
end Concise.FieldModel.PositiveArea
