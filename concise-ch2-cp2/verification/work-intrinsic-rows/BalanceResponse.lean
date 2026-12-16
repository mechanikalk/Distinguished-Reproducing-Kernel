import BalanceGram

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionGram
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
variable {F : Type} [Fld F] {d q p : F}

/-- The Gram matrix here is taken from the original table at the origin
    and the given point. The coefficient vectors need no normalization. -/
theorem section_table (z v w : Pt F) :
    secGram (compactPoint z z).1 v w =
      (v.1*(compactPoint po po).1 + v.2*(compactPoint z po).1)*w.1† +
      (v.1*(compactPoint po z).1 + v.2*(compactPoint z z).1)*w.2† := by
  have l : (compactPoint (po : Pt F) po).1 = 𝟙 := by dsimp only [compactPoint,po,h]; xring
  have a : (compactPoint z po).1 = 𝟙 := by dsimp only [compactPoint,po,h]; xring
  have b : (compactPoint po z).1 = 𝟙 := by dsimp only [compactPoint,po,h]; xring
  rw [l,a,b]
  xring [secGram]

/-- Comparing the shifted moment against the same form divides two
    self-adjoint entries. Cancellation uses a nonzero input norm. -/
theorem section_read_fixed (hd : d† = d) (inv : d*q = 𝟙) {v : Pt F}
    (nz : secGram d v v ≠ 𝟘)
    (read : secGram d (stepShift q v) v = p*secGram d v v) : p† = p := by
  have c := congrArg Fld.conj read
  rw [section_swap hd,← section_adjoint hd inv,cjM,section_swap hd,read] at c
  exact mul_cancel nz ((mulC _ _).trans (c.symm.trans (mulC _ _)))

theorem section_read_law (hd : d† = d) (inv : d*q = 𝟙) {v : Pt F}
    (nz : secGram d v v ≠ 𝟘)
    (read : secGram d (stepShift q v) v = p*secGram d v v) :
    secGram d (stepShift q (stepSum q v)) (stepSum q v) =
      p*secGram d (stepSum q v) (stepSum q v) ↔ p*p = q := by
  rw [section_moment_update hd inv,section_norm_update hd inv,read]
  have rhs (n : F) : p*((𝟙+q)*n + two*(p*n)) =
      (𝟙+q)*(p*n) + two*(p*p)*n := by xring
  rw [rhs]
  constructor
  · intro eq
    have k := (add_cancel eq).symm
    exact mul_cancel two_ne (mul_cancel nz
      ((mulC _ _).trans (k.trans (mulC _ _))))
  intro sq
  rw [sq]

/-- Either sign of a nonzero root may be used, except when the sections
    coincide and one sign would cancel both. In that case choose 1. -/
theorem section_root_choice (root : ∃ p : F, p† = p ∧ p*p = q) :
    ∃ p : F, p† = p ∧ p*p = q ∧ 𝟙+p ≠ 𝟘 := by
  obtain ⟨a,fa,sq⟩ := root
  rcases Fld.dec (𝟙+a) 𝟘 with e|n
  · rw [neg_unique e] at sq
    exact ⟨𝟙,cj1,(show (𝟙:F)*𝟙 = -𝟙*(-𝟙) by xring).trans sq,two_ne⟩
  exact ⟨a,fa,sq,n⟩

/-- One comparison retained through a step of the projector sum is
    equivalent to an internally fixed square root of the reciprocal
    diagonal. Both input and output norms are required to be nonzero. -/
theorem section_response_iff (hd : d†=d) (inv : d*q=𝟙) :
    (∃ (v : Pt F) (p : F), secGram d v v ≠ 𝟘 ∧
      secGram d (stepSum q v) (stepSum q v) ≠ 𝟘 ∧
      secGram d (stepShift q v) v = p*secGram d v v ∧
      secGram d (stepShift q (stepSum q v)) (stepSum q v) =
        p*secGram d (stepSum q v) (stepSum q v)) ↔
    ∃ p : F, p†=p ∧ p*p=q := by
  constructor
  · rintro ⟨v,p,nz,_,read,again⟩
    exact ⟨p,section_read_fixed hd inv nz read,(section_read_law hd inv nz read).mp again⟩
  intro root
  obtain ⟨p,fp,sq,hp⟩ := section_root_choice root
  let v : Pt F := (𝟙,p)
  have norm : secGram d v v = two*(𝟙+p) := by
    dsimp only [secGram,v]
    rw [cj1,fp]
    calc
      _ = (𝟙+p) + (p + d*(p*p)) := by xring
      _ = _ := by rw [sq,inv]; xring [two]
  have nz : secGram d v v ≠ 𝟘 := norm.symm ▸ mul_ne two_ne hp
  have tv : stepShift q v = sm p v := by
    apply pair_eq <;> dsimp only [stepShift,v,sm] <;> rw [mul1]
    exact sq.symm
  have read : secGram d (stepShift q v) v = p*secGram d v v := by
    rw [tv]
    xring [secGram,sm]
  refine ⟨v,p,nz,?_,read,(section_read_law hd inv nz read).mpr sq⟩
  have e : secGram d (stepSum q v) (stepSum q v) = ((𝟙+p)*(𝟙+p))*secGram d v v := by
    rw [section_norm_update hd inv,read,← sq]
    xring [two]
  rw [e]
  exact mul_ne (mul_ne hp hp) nz

#print axioms section_table
#print axioms section_read_fixed
#print axioms section_read_law
#print axioms section_root_choice
#print axioms section_response_iff
end Concise.FieldModel.SectionGram
