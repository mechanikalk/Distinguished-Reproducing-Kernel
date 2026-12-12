import NativeCompletedCompanionScalars

/-! The companion-generated operators have the quaternionic normal form
x ↦ a x + b J x. Their value at the first axis determines both coefficients.
The scalar anisotropy theorem ensures that every nonzero form has a genuine
two-sided inverse which is another form. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1000000
namespace Concise.NativeCompanionNormalForm
open NativeCompletedPointGeometry
open NativeCompletedCompanionScalars
open NativeCauchyScalars (star)

def normal (a b : Scalar) (x : Point) : Point :=
  (a*x.1 + -b*star x.2,a*x.2 + b*star x.1)

theorem normal_first (a b : Scalar) : normal a b firstAxis = (a,b) := by
  apply Prod.ext <;> simp only [normal,firstAxis,star_one,star_zero] <;> grind

theorem normal_faithful (a b c d : Scalar) (h : normal a b = normal c d) :
    a=c ∧ b=d := by
  have he := congrFun h firstAxis
  rw [normal_first,normal_first] at he
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem normal_scalar (a : Scalar) : normal a 0 = scalarAction a := by
  funext x
  apply Prod.ext <;> simp only [normal,scalarAction] <;> grind

theorem normal_companion (b : Scalar) : normal 0 b = phaseCompanion b := by
  funext x
  apply Prod.ext <;> simp only [normal,phaseCompanion] <;> grind

theorem normal_expression (a b : Scalar) :
    normal a b = (fun x => pointAdd (scalarAction a x) (scalarAction b (phaseCompanion 1 x))) := by
  funext x
  apply Prod.ext <;> simp only [normal,scalarAction,phaseCompanion,pointAdd] <;> grind

theorem normal_add (a b c d : Scalar) :
    (fun x => pointAdd (normal a b x) (normal c d x)) = normal (a+c) (b+d) := by
  funext x
  apply Prod.ext <;> simp only [normal,pointAdd] <;> grind

theorem normal_compose (a b c d : Scalar) (x : Point) :
    normal a b (normal c d x) = normal (a*c + -b*star d) (a*d+b*star c) x := by
  apply Prod.ext <;> simp only [normal,star_add,star_mul,star_neg,star_involutive] <;> grind

def norm (a b : Scalar) : Scalar := star a*a + star b*b

theorem norm_fixed (a b : Scalar) : star (norm a b) = norm a b := by
  simp only [norm,star_add,star_mul,star_involutive]
  grind

theorem norm_zero_iff (a b : Scalar) : norm a b = 0 ↔ a=0 ∧ b=0 := by
  constructor
  · exact fun h => NativeCauchyScalarPositive.anisotropy a b h
  · rintro ⟨rfl,rfl⟩
    unfold norm
    grind

theorem normal_zero_iff (a b : Scalar) : normal a b = (fun _ => origin) ↔ norm a b = 0 := by
  rw [norm_zero_iff]
  constructor
  · intro h
    have he := congrFun h firstAxis
    rw [normal_first] at he
    exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  · rintro ⟨rfl,rfl⟩
    rw [normal_scalar]
    exact funext scalarAction_zero

def reciprocal (a b : Scalar) : Point → Point :=
  normal (star a*(norm a b)⁻¹) (-b*(norm a b)⁻¹)

theorem reciprocal_left (a b : Scalar) (h : norm a b ≠ 0) (x : Point) :
    reciprocal a b (normal a b x) = x := by
  rw [reciprocal,normal_compose]
  have h₁ := NativeCompletedPhaseCoverage.cancel _ h
  have h₂ : star a*(norm a b)⁻¹*a + -(-b*(norm a b)⁻¹)*star b = 1 := by
    unfold norm at *
    grind
  have h₃ : star a*(norm a b)⁻¹*b + -b*(norm a b)⁻¹*star a = 0 := by grind
  rw [h₂,h₃,normal_scalar,scalarAction_one]

theorem reciprocal_right (a b : Scalar) (h : norm a b ≠ 0) (x : Point) :
    normal a b (reciprocal a b x) = x := by
  rw [reciprocal,normal_compose,star_mul,star_neg,NativeCauchyScalars.star_inverse,norm_fixed,
    star_mul,star_involutive,NativeCauchyScalars.star_inverse,norm_fixed]
  have h₁ := NativeCompletedPhaseCoverage.cancel _ h
  have h₂ : a*(star a*(norm a b)⁻¹) + -b*(-star b*(norm a b)⁻¹) = 1 := by
    unfold norm at *
    grind
  have h₃ : a*(-b*(norm a b)⁻¹) + b*(a*(norm a b)⁻¹) = 0 := by grind
  rw [h₂,h₃,normal_scalar,scalarAction_one]

theorem right_inverse_forces (a b : Scalar) (g : Point → Point)
    (h : ∀ x, normal a b (g x)=x) : norm a b ≠ 0 ∧ g = reciprocal a b := by
  have hn : norm a b ≠ 0 := by
    intro hz
    have he := h firstAxis
    rw [(normal_zero_iff a b).mpr hz] at he
    exact nontrivial_point he.symm
  refine ⟨hn,?_⟩
  funext x
  exact (reciprocal_left a b hn (g x)).symm.trans (congrArg (reciprocal a b) (h x))

theorem generated_normal (a b : Scalar) : Generated (normal a b) := by
  rw [normal_expression]
  exact Generated.add _ _ (every_scalar_generated a)
    (Generated.compose _ _ (every_scalar_generated b) (Generated.phase _ one_phase_unit))

theorem generated_iff (f : Point → Point) : Generated f ↔ ∃ a b, f = normal a b := by
  constructor
  · intro h
    induction h with
    | phase d _ => exact ⟨0,d,(normal_companion d).symm⟩
    | add f g _ _ hf hg =>
      obtain ⟨a,b,rfl⟩ := hf
      obtain ⟨c,d,rfl⟩ := hg
      exact ⟨_,_,normal_add a b c d⟩
    | compose f g _ _ hf hg =>
      obtain ⟨a,b,rfl⟩ := hf
      obtain ⟨c,d,rfl⟩ := hg
      exact ⟨_,_,funext (normal_compose a b c d)⟩
    | inverse f g _ hfg _ hf =>
      obtain ⟨a,b,rfl⟩ := hf
      exact ⟨_,_,(right_inverse_forces a b g hfg).2⟩
  · rintro ⟨a,b,rfl⟩
    exact generated_normal a b

theorem unique_normal (f : Point → Point) (hf : Generated f) :
    f = normal (f firstAxis).1 (f firstAxis).2 := by
  obtain ⟨a,b,rfl⟩ := (generated_iff f).mp hf
  rw [normal_first]

theorem generated_inverse (f : Point → Point) (hf : Generated f) (hn : f ≠ (fun _ => origin)) :
    ∃ g, Generated g ∧ (∀ x, f (g x)=x) ∧ (∀ x, g (f x)=x) ∧
      ∀ k, (∀ x, f (k x)=x) → k=g := by
  obtain ⟨a,b,rfl⟩ := (generated_iff f).mp hf
  have h : norm a b ≠ 0 := fun h => hn ((normal_zero_iff a b).mpr h)
  exact ⟨reciprocal a b,generated_normal _ _,reciprocal_right a b h,reciprocal_left a b h,
    fun k hk => (right_inverse_forces a b k hk).2⟩

end Concise.NativeCompanionNormalForm
