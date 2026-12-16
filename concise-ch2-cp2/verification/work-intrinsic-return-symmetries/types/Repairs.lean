namespace Concise.Front.Scope

universe u_1

theorem nil : oldType% List.eq_nil_iff_forall_not_mem := by
  intro α xs
  constructor
  · intro h x
    rw [h]
    exact List.not_mem_nil
  · intro h
    cases xs with
    | nil => rfl
    | cons x ys => exact (h x List.mem_cons_self).elim

theorem empty : oldType% Finset.eq_empty_iff_forall_notMem := by
  intro α s
  constructor
  · intro h
    rw [h]
    exact Finset.notMem_empty
  · exact Finset.eq_empty_of_forall_notMem

theorem diagonal : oldType% Concise.FoundationBoundary.diagonal_outside_supported_fragment :=
  rejectsDiagonal

theorem closed : oldType% Concise.CubicCertificate.formula_closed :=
  (Concise.ConstructiveScope.formulaClosed_legacy _).mp rfl

theorem eraseFilter : oldType% List.Nodup.erase_eq_filter := by
  intro α beq law l d a
  induction d with
  | nil => rfl
  | cons m _n ih =>
    rename_i b t
    cases boolSplit b a with
    | inl h =>
      subst b
      rw [boolEraseHit a a rfl, List.filter_cons_of_neg (by simp)]
      exact (List.filter_eq_self.mpr (fun x hx => bne_iff_ne.mpr (Ne.symm (m x hx)))).symm
    | inr h =>
      rw [boolEraseMiss a b h, List.filter_cons_of_pos (p := fun x => x != a) (bne_iff_ne.mpr h), ih]

end Concise.Front.Scope
