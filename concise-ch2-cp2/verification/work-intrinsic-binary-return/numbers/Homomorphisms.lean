namespace Concise.Front

universe u_1 u_2 u_3 u_4 u_5 u_6

theorem realZeroCast : oldType% Real.commRing._proof_14 := Real.ofCauchy_zero
theorem complexNatCast : oldType% Complex.addGroupWithOne._proof_3 := fun _ => rfl

theorem composeZero : oldType% AddMonoidHom.comp._proof_1 := by
  intro M N P m n p g f
  exact (congrArg g f.map_zero').trans g.map_zero'

theorem composeAddition : oldType% AddMonoidHom.comp._proof_2 := by
  intro M N P m n p g f x y
  exact (congrArg g (f.map_add' x y)).trans (g.map_add' _ _)

theorem composeProduct : oldType% MulHom.comp._proof_1 := by
  intro M N P m n p g f x y
  exact (congrArg g (f.map_mul' x y)).trans (g.map_mul' _ _)

theorem composeOne : oldType% RingHom.comp._proof_1 := by
  intro M N P m n p g f
  exact (congrArg g f.map_one').trans g.map_one'

theorem preserveZeroLeft : oldType% Function.Injective.mulZeroClass._proof_3 := by
  intro M N m n p f j z t a
  apply j
  rw [t,z,zero_mul]

theorem preserveZeroRight : oldType% Function.Injective.mulZeroClass._proof_4 := by
  intro M N m n p f j z t a
  apply j
  rw [t,z,mul_zero]

theorem equivalenceData : oldType% RingEquiv.instEquivLike._proof_1 := by
  intro R S a b c d e f h k
  rcases e with ⟨⟨x,y,l,r⟩,_,_⟩
  rcases f with ⟨⟨u,v,m,n⟩,_,_⟩
  cases h; cases k
  rfl

theorem smulSum : oldType% nsmul_add := by
  intro M m a b n
  induction n with
  | zero => rw [zero_smul,zero_smul,zero_smul,zero_add]
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul,succ_nsmul,ih]
    rw [add_assoc,← add_assoc (n • b),add_comm (n • b) a,add_assoc a,add_assoc]

theorem reorderFold : oldType% List.Perm.foldr_eq := by
  intro α β f a b c h z
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (f _) ih
  | swap x y l => exact c.left_comm _ _ _
  | trans _ _ ih jh => exact ih.trans jh

end Concise.Front
