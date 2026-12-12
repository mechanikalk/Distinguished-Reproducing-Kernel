import NativeJointElaboration

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
namespace Concise.NativeJointElaboration
open NativeJointSyntax

theorem lookup_index (v : Var Γ a) : lookup Γ v.index = some a := by
  induction v with
  | zero => rfl
  | succ v ih => simpa [Var.index, lookup] using ih

theorem infer_erase (t : TypedTerm Γ a) : infer Γ (eraseTerm t) = some a := by
  induction t <;> simp_all [eraseTerm, infer, lookup_index]

theorem wellFormed_erase (p : TypedFormula Γ) : wellFormed Γ (eraseFormula p) = true := by
  induction p <;> simp_all [eraseFormula, wellFormed, infer_erase]

theorem lookupVar_type (Γ : List Ty) (n : Nat) :
    (lookupVar Γ n).map Sigma.fst = lookup Γ n := by
  induction Γ generalizing n with
  | nil => rfl
  | cons a Γ ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [lookupVar, lookup]
      cases h : lookupVar Γ n with
      | none => simpa [h] using ih n
      | some v => simpa [h] using ih n

theorem elaborate_type (Γ : List Ty) (t : Term) :
    infer Γ t = (elaborate Γ t).map Sigma.fst := by
  induction t generalizing Γ with
  | bound n =>
    have h := (lookupVar_type Γ n).symm
    cases hv : lookupVar Γ n <;> simp_all [elaborate, infer]
  | free n => rfl
  | zero => rfl
  | one => rfl
  | boolean b => rfl
  | nil a => rfl
  | neg t ih =>
    have hi := ih Γ
    cases h : elaborate Γ t with
    | none => simp_all [elaborate, infer]
    | some v =>
      rcases v with ⟨a, v⟩
      cases a <;> simp_all [elaborate, infer, expect]
  | inv t ih =>
    have hi := ih Γ
    cases h : elaborate Γ t with
    | none => simp_all [elaborate, infer]
    | some v =>
      rcases v with ⟨a, v⟩
      cases a <;> simp_all [elaborate, infer, expect]
  | star t ih =>
    have hi := ih Γ
    cases h : elaborate Γ t with
    | none => simp_all [elaborate, infer]
    | some v =>
      rcases v with ⟨a, v⟩
      cases a <;> simp_all [elaborate, infer, expect]
  | fst t ih =>
    have hi := ih Γ
    cases h : elaborate Γ t with
    | none => simp_all [elaborate, infer]
    | some v =>
      rcases v with ⟨a, v⟩
      cases a <;> simp_all [elaborate, infer, expect]
  | snd t ih =>
    have hi := ih Γ
    cases h : elaborate Γ t with
    | none => simp_all [elaborate, infer]
    | some v =>
      rcases v with ⟨a, v⟩
      cases a <;> simp_all [elaborate, infer, expect]
  | add a b iha ihb =>
    have ha := iha Γ
    have hb := ihb Γ
    cases ea : elaborate Γ a with
    | none => simp_all [elaborate, infer]
    | some va =>
      rcases va with ⟨ta, va⟩
      cases eb : elaborate Γ b with
      | none => simp_all [elaborate, infer, expect]
      | some vb =>
        rcases vb with ⟨tb, vb⟩
        cases ta <;> cases tb <;> simp_all [elaborate, infer, expect]
  | mul a b iha ihb =>
    have ha := iha Γ
    have hb := ihb Γ
    cases ea : elaborate Γ a with
    | none => simp_all [elaborate, infer]
    | some va =>
      rcases va with ⟨ta, va⟩
      cases eb : elaborate Γ b with
      | none => simp_all [elaborate, infer, expect]
      | some vb =>
        rcases vb with ⟨tb, vb⟩
        cases ta <;> cases tb <;> simp_all [elaborate, infer, expect]
  | pair a b iha ihb =>
    have ha := iha Γ
    have hb := ihb Γ
    cases ea : elaborate Γ a with
    | none => simp_all [elaborate, infer]
    | some va =>
      rcases va with ⟨ta, va⟩
      cases eb : elaborate Γ b with
      | none => simp_all [elaborate, infer, expect]
      | some vb =>
        rcases vb with ⟨tb, vb⟩
        simp_all [elaborate, infer]
  | lam a t ih =>
    have hi := ih (a :: Γ)
    cases h : elaborate (a :: Γ) t <;> simp_all [elaborate, infer]
  | app f t ihf iht =>
    have hf := ihf Γ
    have ht := iht Γ
    cases ef : elaborate Γ f with
    | none => simp_all [elaborate, infer]
    | some vf =>
      rcases vf with ⟨tf, vf⟩
      cases et : elaborate Γ t with
      | none => cases tf <;> simp_all [elaborate, infer]
      | some vt =>
        rcases vt with ⟨tt, vt⟩
        cases tf <;> simp_all [elaborate, infer, expect]
        rename_i dom cod
        by_cases h : dom = tt
        · subst tt; simp
        · simp [h, Ne.symm h]
  | cons a xs iha ihxs =>
    have ha := iha Γ
    have hxs := ihxs Γ
    cases ea : elaborate Γ a with
    | none => simp_all [elaborate, infer]
    | some va =>
      rcases va with ⟨ta, va⟩
      cases exs : elaborate Γ xs with
      | none => simp_all [elaborate, infer]
      | some vxs =>
        rcases vxs with ⟨txs, vxs⟩
        cases txs <;> simp_all [elaborate, infer, expect]
        rename_i a
        by_cases h : ta = a
        · subst ta; simp
        · have h' : Ty.list a ≠ Ty.list ta := by
            intro e
            injection e with e
            exact h e.symm
          simp [h, h']
  | map xs body ihxs ihb =>
    have hxs := ihxs Γ
    cases exs : elaborate Γ xs with
    | none => simp_all [elaborate, infer]
    | some vxs =>
      rcases vxs with ⟨txs, vxs⟩
      cases txs <;> simp_all [elaborate, infer]
      rename_i a
      have hb := ihb (a :: Γ)
      cases eb : elaborate (a :: Γ) body <;> simp_all [elaborate, infer]
  | sum xs body ihxs ihb =>
    have hxs := ihxs Γ
    cases exs : elaborate Γ xs with
    | none => simp_all [elaborate, infer]
    | some vxs =>
      rcases vxs with ⟨txs, vxs⟩
      cases txs <;> simp_all [elaborate, infer]
      rename_i a
      have hb := ihb (a :: Γ)
      cases eb : elaborate (a :: Γ) body with
      | none => simp_all [elaborate, infer]
      | some vb =>
        rcases vb with ⟨tb, vb⟩
        cases tb <;> simp_all [elaborate, infer, expect]
  | ite c a b ihc iha ihb =>
    have hc := ihc Γ
    have ha := iha Γ
    have hb := ihb Γ
    cases ec : elaborate Γ c with
    | none => simp_all [elaborate, infer]
    | some vc =>
      rcases vc with ⟨tc, vc⟩
      cases tc <;> simp_all [elaborate, infer, expect]
      cases ea : elaborate Γ a with
      | none => simp_all [elaborate, infer, expect]
      | some va =>
        rcases va with ⟨ta, va⟩
        cases eb : elaborate Γ b with
        | none => simp_all [elaborate, infer, expect]
        | some vb =>
          rcases vb with ⟨tb, vb⟩
          simp_all [elaborate, infer, expect]
          by_cases h : ta = tb
          · subst tb; simp
          · simp [h, Ne.symm h]

end Concise.NativeJointElaboration
