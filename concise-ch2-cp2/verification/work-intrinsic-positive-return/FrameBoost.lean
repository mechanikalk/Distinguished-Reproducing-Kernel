import GlueModels

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.EventFrame
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open SectionGlue CycleForms PhaseGrowth
variable {F : Type} [Fld F] {a b x y i : F}

/-- A nonzero displacement in a finite signed boost changes its time coefficient. -/
theorem frame_height (nb : b ≠ 𝟘) (hyp : a*a + -(b*b) = 𝟙) : a ≠ 𝟙 := by
  intro eq
  rw [eq,mul1] at hyp
  exact mul_ne nb nb (neg_inj ((add_cancel (hyp.trans (add0 _).symm)).trans neg_zero.symm))

/-- The two compact diagonal observations recover the occupied spatial
    axis and unit norm, without an inverse to cubing at general scalars. -/
theorem frame_axis (fa : a†=a) (na : a ≠ 𝟙)
    (unit : kk (𝟘,x,y) (𝟘,x,y) = kk (𝟙,po) (𝟙,po))
    (move : kk (H a b (𝟘,x,y)) (𝟘,x,y) = kk (H a b (𝟙,po)) (𝟙,po)) :
    x*x†=𝟙 ∧ y=𝟘 := by
  have n : x*x† + y*y† = 𝟙 := by
    apply fixed_cube (by fring) cj1
    refine Eq.trans ?_ (unit.trans ?_) <;> apply congrArg cu <;> fring [hh,po]
  have m : a*(x*x†) + y*y† = a := by
    apply fixed_cube (by rw [cjA,cjM,fa]; fring) fa
    refine Eq.trans ?_ (move.trans ?_) <;> apply congrArg cu <;> fring [hh,H,po]
  have cancel : y*y† = a*(y*y†) :=
    add_cancel (m.trans (by rw [←mulD,n,mul1]))
  have zero : y=𝟘 := by
    rcases Fld.dec y 𝟘 with z|nz
    · exact z
    apply False.elim
    apply na
    apply mul_cancel (mul_ne nz (cj_ne nz))
    rw [mulC _ a,←cancel,mul1]
  rw [zero,zero_mul,add0] at n
  exact ⟨n,zero⟩

/-- The third reading gives a skew cubic directly. It need not give
    a unique cube root of this reading. -/
theorem frame_order (nb : b ≠ 𝟘)
    (swap : kk (H a b (𝟘,x,y)) (-𝟙,po) = kk (H a b (𝟙,po)) (𝟘,x,y)) :
    (cu x)† = -(cu x) := by
  have l : hh (H a b (𝟘,x,y)) (-𝟙,po) = -(b*x) := by fring [H,hh,po]
  have r : hh (H a b (𝟙,po)) (𝟘,x,y) = b*x† := by fring [H,hh,po]
  change cu (hh (H a b (𝟘,x,y)) (-𝟙,po)) = cu (hh (H a b (𝟙,po)) (𝟘,x,y)) at swap
  rw [l,r] at swap
  apply mul_cancel (show cu b ≠ 𝟘 from mul_ne (mul_ne nb nb) nb)
  refine Eq.trans ?_ (swap.symm.trans ?_) <;> fring [cu]

theorem frame_cube_phase (n : x*x† = 𝟙) (sk : (cu x)† = -(cu x)) :
    cu x * cu x = -𝟙 := by
  have unit : cu x * (cu x)† = 𝟙 := by
    calc
      _ = cu (x*x†) := by fring [cu]
      _ = 𝟙 := by rw [n,cu,mul1,mul1]
  rw [sk,mul_neg] at unit
  exact (neg_neg _).symm.trans (congrArg Neg.neg unit)

/-- A compact zero with the time axis means that the first component
    vanishes. This is a statement about homogeneous representatives. -/
theorem frame_zero (P : P3 F) : kk P (𝟙,po)=𝟘 ↔ P.1=𝟘 := by
  have id : hh P (𝟙,po)=P.1 := by fring [hh,po]
  change cu (hh P (𝟙,po))=𝟘 ↔ P.1=𝟘
  rw [id,cu]
  constructor
  · intro cube
    rcases Fld.dec P.1 𝟘 with z|nz
    · exact z
    exact (mul_ne (mul_ne nz nz) nz cube).elim
  intro z
  rw [z,mul_zero]

/-- Three old cubic labels carried with a single boost column and
    an orthogonal reference produce a surviving image at the first mark. -/
theorem frame_read (fa : a†=a) (nb : b≠𝟘) (hyp : a*a + -(b*b) = 𝟙)
    (P : P3 F) (orth : kk P (𝟙,po)=𝟘)
    (unit : kk P P = kk (𝟙,po) (𝟙,po))
    (move : kk (H a b P) P = kk (H a b (𝟙,po)) (𝟙,po))
    (swap : kk (H a b P) (-𝟙,po) = kk (H a b (𝟙,po)) P) :
    P.1=𝟘 ∧ P.2.2=𝟘 ∧ P.2.1 * P.2.1†=𝟙 ∧
    (cu P.2.1)† = -(cu P.2.1) ∧ cu P.2.1 * cu P.2.1 = -𝟙 ∧
    Recurrent compactPoint negPoint po pe (sm (cu P.2.1) pe) := by
  rcases P with ⟨t,x,y⟩
  have z : t=𝟘 := (frame_zero _).mp orth
  subst t
  obtain ⟨n,s⟩ := frame_axis fa (frame_height nb hyp) unit move
  have sk := frame_order nb swap
  have sq := frame_cube_phase n sk
  exact ⟨rfl,s,n,sk,sq,recurrent_read.mpr ⟨pe_ne,_,sq,sk,rfl⟩⟩

#print axioms frame_height
#print axioms frame_axis
#print axioms frame_order
#print axioms frame_cube_phase
#print axioms frame_zero
#print axioms frame_read
end Concise.FieldModel.EventFrame
