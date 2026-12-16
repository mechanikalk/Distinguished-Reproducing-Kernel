import RowsEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PolarHom
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open CycleForms PhaseGrowth
variable {F : Type} [Fld F] {a b c d k t z : F}

/-- Reading the cubic instead of a chosen cube root still suffices.
    The phase of the square of the map is common to the two rays. -/
theorem polar_hom_ratio (fd : d†=d) (unit : a*a†*d=𝟙) (free : t*t†=𝟙)
    (first : cu (k*a†)=cu a) (last : cu (k*t†)=cu t) :
    ∃ c : F, c†=c ∧ c*c*d=𝟙 := by
  have sq {v : F} (p : cu (k*v†)=cu v) : cu k * (cu v)†=cu v :=
    Eq.trans (by fring [cu]) p
  let b := cu a * (cu t)†
  have fb : b†=b := by
    unfold b
    rw [cjM,cjJ]
    calc
      _ = (cu a)† * (cu k * (cu t)†) := by rw [sq last]
      _ = (cu k * (cu a)†) * (cu t)† := by fring
      _ = _ := by rw [sq first]
  have norm : b*b*cu d=𝟙 := by
    calc
      _ = b*b†*cu d := by rw [fb]
      _ = cu (a*a†*d) * cu (t*t†) := by unfold b; fring [cu]
      _ = 𝟙 := by rw [unit,free,cu,mul1,mul1,mul1]
  exact ⟨b*d,by rw [cjM,fb,fd],Eq.trans (by fring [cu]) norm⟩

theorem polar_hom_zero {v : F} (p : cu v=𝟘) : v=𝟘 := by
  rcases Fld.dec v 𝟘 with h|n
  · exact h
  exact (mul_ne (mul_ne n n) n p).elim

/-- The image of the unused ray is forced by two zero comparisons.
    No eigenvector or linearity is required of the map. -/
theorem polar_hom_unused (nz : z≠𝟘) (na : a≠𝟘) (nk : k≠𝟘) (W : P3 F)
    (base : kk W (k,𝟘,𝟘)=𝟘) (oblique : kk W (a,a*z,𝟘)=𝟘) :
    ∃ t, W=(𝟘,𝟘,t) := by
  rcases W with ⟨r,s,t⟩
  have hr : r*k†=𝟘 :=
    Eq.trans (by fring [hh]) (polar_hom_zero (v:=hh (r,s,t) (k,𝟘,𝟘)) base)
  have zero : r=𝟘 := mul_cancel (cj_ne nk)
    (Eq.trans (mulC _ _) (hr.trans (mul_zero _).symm))
  subst r
  have hs : s*(a*z)†=𝟘 :=
    Eq.trans (by fring [hh]) (polar_hom_zero (v:=hh (𝟘,s,t) (a,a*z,𝟘)) oblique)
  have zero : s=𝟘 := mul_cancel (cj_ne (mul_ne na nz))
    (Eq.trans (mulC _ _) (hs.trans (mul_zero _).symm))
  exact ⟨t,by rw [zero]⟩

/-- Six transported cubic comparisons suffice. E is carried to the
    requested line. The second step returns E and the unused Y with
    the same multiplier. The image of the requested line is unrestricted. -/
theorem polar_hom_read (W : P3 F)
    (unit : kk (a,a*z,𝟘) (a,a*z,𝟘)=kk (𝟙,𝟘,𝟘) (𝟙,𝟘,𝟘))
    (first : kk (k,𝟘,𝟘) (a,a*z,𝟘)=kk (a,a*z,𝟘) (𝟙,𝟘,𝟘))
    (base : kk W (k,𝟘,𝟘)=kk (𝟘,𝟘,𝟙) (a,a*z,𝟘))
    (oblique : kk W (a,a*z,𝟘)=kk (𝟘,𝟘,𝟙) (𝟙,𝟘,𝟘))
    (free : kk W W=kk (𝟘,𝟘,𝟙) (𝟘,𝟘,𝟙))
    (last : kk (𝟘,𝟘,k) W=kk W (𝟘,𝟘,𝟙)) :
    ∃ c : F, c†=c ∧ c*c*(𝟙+z*z†)=𝟙 := by
  rcases Fld.dec z 𝟘 with h|nz
  · exact ⟨𝟙,cj1,by rw [h,zero_mul,add0,mul1,mul1]⟩
  have u : a*a†*(𝟙+z*z†)=𝟙 := by
    apply fixed_cube (by fring) cj1
    refine Eq.trans ?_ (unit.trans ?_) <;> apply congrArg cu <;> fring [hh]
  have na : a≠𝟘 := by
    intro eq
    rw [eq,zero_mul,zero_mul] at u
    exact Fld.one_ne_zero u.symm
  have l : cu (k*a†)=cu a := by
    refine Eq.trans ?_ (first.trans ?_) <;> apply congrArg cu <;> fring [hh]
  have nk : k≠𝟘 := by
    intro eq
    apply na
    apply polar_hom_zero
    rw [←l,eq,zero_mul,cu,mul_zero]
  have empty (v w : F) : kk (𝟘,𝟘,𝟙) (v,w,𝟘)=𝟘 := by
    have eq : hh (𝟘,𝟘,𝟙) (v,w,𝟘)=𝟘 := by fring [hh]
    change cu (hh (𝟘,𝟘,𝟙) (v,w,𝟘))=𝟘
    rw [eq,cu,mul_zero]
  obtain ⟨t,rfl⟩ := polar_hom_unused nz na nk W
    (base.trans (empty _ _)) (oblique.trans (empty _ _))
  have v : t*t†=𝟙 := by
    apply fixed_cube (by fring) cj1
    refine Eq.trans ?_ (free.trans ?_) <;> apply congrArg cu <;> fring [hh]
  apply polar_hom_ratio (by fring) u v l
  refine Eq.trans ?_ (last.trans ?_) <;> apply congrArg cu <;> fring [hh]

#print axioms polar_hom_ratio
#print axioms polar_hom_zero
#print axioms polar_hom_unused
#print axioms polar_hom_read
end Concise.FieldModel.PolarHom
