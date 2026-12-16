namespace Concise.Front
universe u_1 u_2 u_3 u_4 u_5 u_6

theorem compWithIdentity : oldType% LinearEquiv.conj._proof_1 :=
  by intro R S a b f; exact ⟨rfl⟩
theorem compWithInverse : oldType% LinearEquiv.conj._proof_2 := by
  intro R S a b f g inv
  exact ⟨inv.comp_eq₂⟩
theorem compWithIdentityRev : oldType% LinearEquiv.conj._proof_3 :=
  by intro R S a b f; exact ⟨rfl⟩
theorem compWithInverseRev : oldType% LinearEquiv.conj._proof_4 := by
  intro R S a b f g inv
  exact ⟨inv.comp_eq₂⟩

theorem linearData : oldType% LinearEquiv.instEquivLike._proof_1 := by
  intro R S M N r s m n i j σ τ u v f g h k
  rcases f with ⟨⟨⟨_,_⟩,_⟩,_,_,_⟩
  rcases g with ⟨⟨⟨_,_⟩,_⟩,_,_,_⟩
  cases h
  cases k
  rfl

theorem linearComposeAdd : oldType% LinearMap.comp._proof_2 := by
  intro R S T M N L r s t m n l i j k σ τ f g x y
  exact (congrArg f (g.map_add' x y)).trans (f.map_add' _ _)

theorem linearComposeScale : oldType% LinearMap.comp._proof_3 := by
  intro R S T M N L r s t m n l i j k σ τ ξ q f g a x
  have e : τ (σ a) = ξ a := congrArg (fun h : R →+* T => h a) q.comp_eq
  exact (congrArg f (g.map_smulₛₗ a x)).trans
    ((f.map_smulₛₗ _ _).trans (congrArg (fun b => b • f (g x)) e))

theorem sumMapAdd : oldType% LinearMap.instAdd._proof_1 := by
  intro R S M N r s m n i j σ f g x y
  change f (x+y) + g (x+y) = (f x + g x) + (f y + g y)
  rw [f.map_add,g.map_add,add_assoc,← add_assoc (f y),add_comm (f y) (g x),add_assoc,add_assoc]

theorem sumMapScale : oldType% LinearMap.instAdd._proof_2 := by
  intro R S M N r s m n i j σ f g a x
  change f (a • x) + g (a • x) = σ a • (f x + g x)
  rw [f.map_smulₛₗ,g.map_smulₛₗ,smul_add]

theorem scaleMapAdd : oldType% LinearMap.instSMul._proof_1 := by
  intro R T S M N r t m n i j σ b a f x y
  exact (congrArg (fun z => a • z) (f.map_add' x y)).trans (smul_add _ _ _)

theorem scaleMapScale : oldType% LinearMap.instSMul._proof_2 := by
  intro R T S M N r t m n i j σ b comm a f c x
  exact (congrArg (fun z => a • z) (f.map_smulₛₗ c x)).trans
    (SMulCommClass.smul_comm (σ c) a (f x)).symm

theorem nullMapAdd : oldType% LinearMap.instZero._proof_1 := by
  intro M N m n x y
  exact (zero_add (0:N)).symm

theorem nullMapScale : oldType% LinearMap.instZero._proof_2 := by
  intro R S M N r s m n i j σ a x
  exact (smul_zero (σ a) : σ a • (0:N) = 0).symm

theorem inverseMapAdd : oldType% LinearMap.inverse._proof_1 := by
  intro R S M N r s m n i j σ f g l h x y
  apply Function.LeftInverse.injective (g:=g) (f:=f) l
  rw [h,f.map_add,h,h]

theorem inverseMapScale : oldType% LinearMap.inverse._proof_2 := by
  intro R S M N r s m n i j σ τ inv f g l h a b
  have e : σ (τ a) = a := congrArg (fun F : S →+* S => F a) inv.comp_eq₂
  apply Function.LeftInverse.injective (g:=g) (f:=f) l
  rw [h,f.map_smulₛₗ,e,h]

theorem algebraCommuting : oldType% Algebra.to_smulCommClass := by
  intro R A r a h
  constructor
  intro s x y
  change s • (x * y) = x * (s • y)
  rw [h.smul_def',h.smul_def',← mul_assoc,h.commutes',mul_assoc]

end Concise.Front
