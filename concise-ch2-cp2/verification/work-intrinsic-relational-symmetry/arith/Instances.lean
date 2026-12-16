namespace Concise.Front

theorem acgOne : oldType% Rat.addCommGroup._proof_1 := addOneProduct
theorem acgTwo : oldType% Rat.addCommGroup._proof_2 := addOneProduct
theorem acgThree : oldType% Rat.addCommGroup._proof_3 := fun n => negProduct (Rat.ofInt (↑(n+1):Int))

theorem cgFour : oldType% Rat.commGroupWithZero._proof_4 := zeroTimes
theorem cgFive : oldType% Rat.commGroupWithZero._proof_5 := timesZero

theorem crTwo : oldType% Rat.commRing._proof_2 := addOneRat
theorem crFour : oldType% Rat.commRing._proof_4 := fun _ => rfl
theorem crTen : oldType% Rat.commRing._proof_10 := subtract
theorem crEleven : oldType% Rat.commRing._proof_11 := zeroTimes
theorem crTwelve : oldType% Rat.commRing._proof_12 := addOneProduct
theorem crThirteen : oldType% Rat.commRing._proof_13 := acgThree
theorem crFourteen : oldType% Rat.commRing._proof_14 := negCancel

theorem nnNumerator (q : NNRat) : (q:Rat).num = (↑q.num:Int) := by
  change (q:Rat).num = ↑(q:Rat).num.natAbs
  have h := (readLe (q:Rat).den_pos (showZero _) (base q)).mp q.2
  obtain ⟨d,t⟩ := leWitness.mp h
  rw [shiftZero] at t
  rw [t]; rfl

theorem fieldOne : oldType% Rat.instField._proof_1 := by
  intro q
  have h := intRepresentation q
  rw [nnNumerator] at h
  exact h

theorem fieldTwo : oldType% Rat.instField._proof_2 := fun _ _ => rfl
theorem fieldThree : oldType% Rat.instField._proof_3 := intRepresentation
theorem fieldFour : oldType% Rat.instField._proof_4 := fun _ _ => rfl

theorem sharpOrder : oldType% Rat.instIsStrictOrderedRing := by
  refine {
    add_le_add_left := fun a b h c => (stableShift a b c).mpr h
    add_le_add_right := ?_
    le_of_add_le_add_left := ?_
    le_of_add_le_add_right := fun a b c => (stableShift b c a).mp
    zero_le_one := ?_
    exists_pair_ne := ?_
    mul_lt_mul_of_pos_left := ?_
    mul_lt_mul_of_pos_right := fun {_} p {_ _} h => ratScaled p h }
  · intro a b h c; rw [addCommute,addCommute c]; exact (stableShift a b c).mpr h
  · intro a b c h; rw [addCommute,addCommute a] at h; exact (stableShift b c a).mp h
  · change Rat.blt 1 0 = false
    rfl
  · exact ⟨0,1,fun h => Nat.noConfusion (congrArg (fun a : Rat => a.num.natAbs) h)⟩
  · intro a p b c h; rw [commute,commute a]; exact ratScaled p h

end Concise.Front
