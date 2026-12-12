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

theorem elaborateFormula_formation (Γ : List Ty) (p : Formula) :
    wellFormed Γ p = (elaborateFormula Γ p).isSome := by
  induction p generalizing Γ with
  | truth => rfl
  | falsity => rfl
  | eq a b =>
    have ha := elaborate_type Γ a
    have hb := elaborate_type Γ b
    cases ea : elaborate Γ a with
    | none => simp_all [wellFormed, elaborateFormula]
    | some va =>
      rcases va with ⟨ta, va⟩
      cases eb : elaborate Γ b with
      | none => simp_all [wellFormed, elaborateFormula]
      | some vb =>
        rcases vb with ⟨tb, vb⟩
        simp_all [wellFormed, elaborateFormula, expect]
        by_cases h : ta = tb
        · subst tb; simp
        · simp [h, Ne.symm h]
  | conj p q ihp ihq =>
    have hp := ihp Γ
    have hq := ihq Γ
    cases ep : elaborateFormula Γ p <;> cases eq : elaborateFormula Γ q <;>
      simp_all [wellFormed, elaborateFormula]
  | imp p q ihp ihq =>
    have hp := ihp Γ
    have hq := ihq Γ
    cases ep : elaborateFormula Γ p <;> cases eq : elaborateFormula Γ q <;>
      simp_all [wellFormed, elaborateFormula]
  | all a p ih =>
    have hp := ih (a :: Γ)
    cases ep : elaborateFormula (a :: Γ) p <;> simp_all [wellFormed, elaborateFormula]
  | ex a p ih =>
    have hp := ih (a :: Γ)
    cases ep : elaborateFormula (a :: Γ) p <;> simp_all [wellFormed, elaborateFormula]

theorem infer_iff_elaborates (Γ : List Ty) (t : Term) (a : Ty) :
    infer Γ t = some a ↔ ∃ checked : TypedTerm Γ a, elaborate Γ t = some ⟨a, checked⟩ := by
  rw [elaborate_type]
  cases h : elaborate Γ t with
  | none => simp
  | some v =>
    rcases v with ⟨b, v⟩
    constructor
    · intro hab
      have e : b = a := Option.some.inj hab
      subst a
      exact ⟨v, rfl⟩
    · rintro ⟨checked, e⟩
      exact congrArg (Option.map Sigma.fst) e

theorem wellFormed_iff_elaborates (Γ : List Ty) (p : Formula) :
    wellFormed Γ p = true ↔ ∃ checked, elaborateFormula Γ p = some checked := by
  rw [elaborateFormula_formation]
  cases elaborateFormula Γ p <;> simp

theorem lookupVar_erases (Γ : List Ty) (n : Nat) (v : Σ a, Var Γ a)
    (h : lookupVar Γ n = some v) : v.2.index = n := by
  induction Γ generalizing n with
  | nil => simp [lookupVar] at h
  | cons a Γ ih =>
    cases n with
    | zero =>
      simp [lookupVar] at h
      cases h
      rfl
    | succ n =>
      cases e : lookupVar Γ n with
      | none => simp [lookupVar, e] at h
      | some w =>
        rcases w with ⟨b, w⟩
        have hw := ih n ⟨b, w⟩ e
        simp [lookupVar, e] at h
        cases h
        simpa [Var.index] using congrArg Nat.succ hw

theorem elaborate_erases (Γ : List Ty) (t : Term) (v : Σ a, TypedTerm Γ a)
    (h : elaborate Γ t = some v) : eraseTerm v.2 = t := by
  induction t generalizing Γ v with
  | bound n =>
    cases e : lookupVar Γ n with
    | none => simp [elaborate, e] at h
    | some w =>
      rcases w with ⟨a, w⟩
      have hw := lookupVar_erases Γ n ⟨a, w⟩ e
      simp [elaborate, e] at h
      cases h
      simp [eraseTerm, hw]
  | free n => simp [elaborate] at h
  | zero => cases h; rfl
  | one => cases h; rfl
  | boolean b => cases h; rfl
  | nil a => cases h; rfl
  | neg t ih =>
    cases e : elaborate Γ t with
    | none => simp [elaborate, e] at h
    | some w =>
      rcases w with ⟨a, w⟩
      have hw := ih Γ ⟨a, w⟩ e
      cases a <;> simp_all [elaborate, expect, eraseTerm] <;> try (subst v; simp_all [eraseTerm])
  | inv t ih =>
    cases e : elaborate Γ t with
    | none => simp [elaborate, e] at h
    | some w =>
      rcases w with ⟨a, w⟩
      have hw := ih Γ ⟨a, w⟩ e
      cases a <;> simp_all [elaborate, expect, eraseTerm] <;> try (subst v; simp_all [eraseTerm])
  | star t ih =>
    cases e : elaborate Γ t with
    | none => simp [elaborate, e] at h
    | some w =>
      rcases w with ⟨a, w⟩
      have hw := ih Γ ⟨a, w⟩ e
      cases a <;> simp_all [elaborate, expect, eraseTerm] <;> try (subst v; simp_all [eraseTerm])
  | fst t ih =>
    cases e : elaborate Γ t with
    | none => simp [elaborate, e] at h
    | some w =>
      rcases w with ⟨a, w⟩
      have hw := ih Γ ⟨a, w⟩ e
      cases a <;> simp_all [elaborate, expect, eraseTerm] <;> try (subst v; simp_all [eraseTerm])
  | snd t ih =>
    cases e : elaborate Γ t with
    | none => simp [elaborate, e] at h
    | some w =>
      rcases w with ⟨a, w⟩
      have hw := ih Γ ⟨a, w⟩ e
      cases a <;> simp_all [elaborate, expect, eraseTerm] <;> try (subst v; simp_all [eraseTerm])
  | add a b iha ihb =>
    cases ea : elaborate Γ a with
    | none => simp [elaborate, ea] at h
    | some va =>
      rcases va with ⟨ta, va⟩
      have ha := iha Γ ⟨ta, va⟩ ea
      cases eb : elaborate Γ b with
      | none => simp_all [elaborate, expect] <;> try (subst v; simp_all [eraseTerm])
      | some vb =>
        rcases vb with ⟨tb, vb⟩
        have hb := ihb Γ ⟨tb, vb⟩ eb
        cases ta <;> cases tb <;> simp_all [elaborate, expect, eraseTerm] <;> try (subst v; simp_all [eraseTerm])
  | mul a b iha ihb =>
    cases ea : elaborate Γ a with
    | none => simp [elaborate, ea] at h
    | some va =>
      rcases va with ⟨ta, va⟩
      have ha := iha Γ ⟨ta, va⟩ ea
      cases eb : elaborate Γ b with
      | none => simp_all [elaborate, expect] <;> try (subst v; simp_all [eraseTerm])
      | some vb =>
        rcases vb with ⟨tb, vb⟩
        have hb := ihb Γ ⟨tb, vb⟩ eb
        cases ta <;> cases tb <;> simp_all [elaborate, expect, eraseTerm] <;> try (subst v; simp_all [eraseTerm])
  | pair a b iha ihb =>
    cases ea : elaborate Γ a with
    | none => simp [elaborate, ea] at h
    | some va =>
      rcases va with ⟨ta, va⟩
      have ha := iha Γ ⟨ta, va⟩ ea
      cases eb : elaborate Γ b with
      | none => simp_all [elaborate, expect] <;> try (subst v; simp_all [eraseTerm])
      | some vb =>
        rcases vb with ⟨tb, vb⟩
        have hb := ihb Γ ⟨tb, vb⟩ eb
        simp_all [elaborate, eraseTerm] <;> try (subst v; simp_all [eraseTerm])
  | lam a t ih =>
    cases e : elaborate (a :: Γ) t with
    | none => simp [elaborate, e] at h
    | some w =>
      rcases w with ⟨b, w⟩
      have hw := ih (a :: Γ) ⟨b, w⟩ e
      simp_all [elaborate, eraseTerm] <;> try (subst v; simp_all [eraseTerm])
  | app f t ihf iht =>
    cases ef : elaborate Γ f with
    | none => simp [elaborate, ef] at h
    | some vf =>
      rcases vf with ⟨tf, vf⟩
      have hf := ihf Γ ⟨tf, vf⟩ ef
      cases et : elaborate Γ t with
      | none => cases tf <;> simp_all [elaborate] <;> try (subst v; simp_all [eraseTerm])
      | some vt =>
        rcases vt with ⟨tt, vt⟩
        have ht := iht Γ ⟨tt, vt⟩ et
        cases tf <;> simp_all [elaborate, expect, eraseTerm] <;> try (subst v; simp_all [eraseTerm])
        rename_i dom cod
        by_cases e : tt = dom
        · subst tt; simp_all [eraseTerm] <;> try (subst v; simp_all [eraseTerm])
        · simp [e] at h
  | cons a xs iha ihxs =>
    cases ea : elaborate Γ a with
    | none => simp [elaborate, ea] at h
    | some va =>
      rcases va with ⟨ta, va⟩
      have ha := iha Γ ⟨ta, va⟩ ea
      cases exs : elaborate Γ xs with
      | none => simp_all [elaborate] <;> try (subst v; simp_all [eraseTerm])
      | some vxs =>
        rcases vxs with ⟨txs, vxs⟩
        have hxs := ihxs Γ ⟨txs, vxs⟩ exs
        cases txs <;> simp_all [elaborate, expect, eraseTerm] <;> try (subst v; simp_all [eraseTerm])
        rename_i a
        by_cases e : a = ta
        · subst ta; simp_all [eraseTerm] <;> try (subst v; simp_all [eraseTerm])
        · have e' : Ty.list a ≠ Ty.list ta := by
            intro eq
            injection eq with eq
            exact e eq
          simp [e'] at h
  | map xs body ihxs ihb =>
    cases exs : elaborate Γ xs with
    | none => simp [elaborate, exs] at h
    | some vxs =>
      rcases vxs with ⟨txs, vxs⟩
      have hxs := ihxs Γ ⟨txs, vxs⟩ exs
      cases txs <;> simp_all [elaborate] <;> try (subst v; simp_all [eraseTerm])
      rename_i a
      cases eb : elaborate (a :: Γ) body with
      | none => simp_all <;> try (subst v; simp_all [eraseTerm])
      | some vb =>
        rcases vb with ⟨tb, vb⟩
        have hb := ihb (a :: Γ) ⟨tb, vb⟩ eb
        simp_all [eraseTerm] <;> try (subst v; simp_all [eraseTerm])
  | sum xs body ihxs ihb =>
    cases exs : elaborate Γ xs with
    | none => simp [elaborate, exs] at h
    | some vxs =>
      rcases vxs with ⟨txs, vxs⟩
      have hxs := ihxs Γ ⟨txs, vxs⟩ exs
      cases txs <;> simp_all [elaborate] <;> try (subst v; simp_all [eraseTerm])
      rename_i a
      cases eb : elaborate (a :: Γ) body with
      | none => simp_all <;> try (subst v; simp_all [eraseTerm])
      | some vb =>
        rcases vb with ⟨tb, vb⟩
        have hb := ihb (a :: Γ) ⟨tb, vb⟩ eb
        cases tb <;> simp_all [expect, eraseTerm] <;> try (subst v; simp_all [eraseTerm])
  | ite c a b ihc iha ihb =>
    cases ec : elaborate Γ c with
    | none => simp [elaborate, ec] at h
    | some vc =>
      rcases vc with ⟨tc, vc⟩
      have hc := ihc Γ ⟨tc, vc⟩ ec
      cases tc <;> simp_all [elaborate, expect] <;> try (subst v; simp_all [eraseTerm])
      cases ea : elaborate Γ a with
      | none => simp_all <;> try (subst v; simp_all [eraseTerm])
      | some va =>
        rcases va with ⟨ta, va⟩
        have ha := iha Γ ⟨ta, va⟩ ea
        cases eb : elaborate Γ b with
        | none => simp_all <;> try (subst v; simp_all [eraseTerm])
        | some vb =>
          rcases vb with ⟨tb, vb⟩
          have hb := ihb Γ ⟨tb, vb⟩ eb
          simp_all [expect] <;> try (subst v; simp_all [eraseTerm])
          by_cases e : tb = ta
          · subst tb; simp_all [eraseTerm] <;> try (subst v; simp_all [eraseTerm])
          · simp [e] at h


theorem elaborateFormula_erases (Γ : List Ty) (p : Formula) (v : TypedFormula Γ)
    (h : elaborateFormula Γ p = some v) : eraseFormula v = p := by
  induction p generalizing Γ v with
  | truth => cases h; rfl
  | falsity => cases h; rfl
  | eq a b =>
    cases ea : elaborate Γ a with
    | none => simp [elaborateFormula, ea] at h
    | some va =>
      rcases va with ⟨ta, va⟩
      have ha := elaborate_erases Γ a ⟨ta, va⟩ ea
      cases eb : elaborate Γ b with
      | none => simp_all [elaborateFormula]
      | some vb =>
        rcases vb with ⟨tb, vb⟩
        have hb := elaborate_erases Γ b ⟨tb, vb⟩ eb
        by_cases e : tb = ta
        · subst tb
          simp_all [elaborateFormula, expect]
          subst v
          simp_all [eraseFormula]
        · simp_all [elaborateFormula, expect]
  | conj p q ihp ihq =>
    cases ep : elaborateFormula Γ p with
    | none => simp [elaborateFormula, ep] at h
    | some vp =>
      have hp := ihp Γ vp ep
      cases eq : elaborateFormula Γ q with
      | none => simp_all [elaborateFormula]
      | some vq =>
        have hq := ihq Γ vq eq
        simp_all [elaborateFormula]
        subst v
        simp_all [eraseFormula]
  | imp p q ihp ihq =>
    cases ep : elaborateFormula Γ p with
    | none => simp [elaborateFormula, ep] at h
    | some vp =>
      have hp := ihp Γ vp ep
      cases eq : elaborateFormula Γ q with
      | none => simp_all [elaborateFormula]
      | some vq =>
        have hq := ihq Γ vq eq
        simp_all [elaborateFormula]
        subst v
        simp_all [eraseFormula]
  | all a p ih =>
    cases ep : elaborateFormula (a :: Γ) p with
    | none => simp [elaborateFormula, ep] at h
    | some vp =>
      have hp := ih (a :: Γ) vp ep
      simp_all [elaborateFormula]
      subst v
      simp_all [eraseFormula]
  | ex a p ih =>
    cases ep : elaborateFormula (a :: Γ) p with
    | none => simp [elaborateFormula, ep] at h
    | some vp =>
      have hp := ih (a :: Γ) vp ep
      simp_all [elaborateFormula]
      subst v
      simp_all [eraseFormula]

/-- A formation proof selects the actual elaborated formula, without a default. -/
def ofWellFormed (Γ : List Ty) (p : Formula) (h : wellFormed Γ p = true) : TypedFormula Γ :=
  (elaborateFormula Γ p).get (by rw [← elaborateFormula_formation]; exact h)

theorem ofWellFormed_erases (Γ : List Ty) (p : Formula) (h : wellFormed Γ p = true) :
    eraseFormula (ofWellFormed Γ p h) = p := by
  cases e : elaborateFormula Γ p with
  | none => simp [elaborateFormula_formation, e] at h
  | some v =>
    simpa [ofWellFormed, e] using elaborateFormula_erases Γ p v e

end Concise.NativeJointElaboration
