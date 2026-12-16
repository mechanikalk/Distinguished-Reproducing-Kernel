namespace Concise.Front

theorem numberNonzero : oldType% Concise.ProjectiveArithmetic.number_nonzero := by
  intro p h
  exact p.property.1 (congrFun h 0)

theorem tenCases (p : Fin 10 → Prop) (p0 : p 0) (p1 : p 1) (p2 : p 2) (p3 : p 3) (p4 : p 4)
    (p5 : p 5) (p6 : p 6) (p7 : p 7) (p8 : p 8) (p9 : p 9) (i : Fin 10) : p i := by
  obtain ⟨n,h⟩ := i
  cases n
  · exact p0
  rename_i n
  cases n
  · exact p1
  rename_i n
  cases n
  · exact p2
  rename_i n
  cases n
  · exact p3
  rename_i n
  cases n
  · exact p4
  rename_i n
  cases n
  · exact p5
  rename_i n
  cases n
  · exact p6
  rename_i n
  cases n
  · exact p7
  rename_i n
  cases n
  · exact p8
  rename_i n
  cases n
  · exact p9
  rename_i n
  exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 10 n) h)

theorem model_weights : oldType% Concise.CubicBridge.model_weights := by
  intro i
  rw [CompactCubicCore.coefficient_table]
  revert i
  apply tenCases
  all_goals first | exact congrArg Complex.ofReal Real.ofCauchy_one.symm | rfl

theorem coefficient_source : oldType% Concise.CubicBridge.coefficient_source := by
  intro i
  have e : (Drk.FPL.CompactCubicSections.firstDegree i, Drk.FPL.CompactCubicSections.secondDegree i) =
      CompactCubicCore.exponent i := by
    revert i
    apply tenCases
    all_goals rfl
  rw [e]
  exact model_weights i

end Concise.Front
