from pathlib import Path
p=Path(__file__).parent/'NativeJointElaborationCorrect.lean';s=p.read_text();s=s[:s.index('end Concise.NativeJointElaboration')]
s+='''theorem lookupVar_erases (Γ : List Ty) (n : Nat) (v : Σ a, Var Γ a)
    (h : lookupVar Γ n = some v) : v.2.index = n := by
  induction Γ generalizing n v with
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
'''
for c in ['neg','inv','star','fst','snd']:
 s+=f'''  | {c} t ih =>
    cases e : elaborate Γ t with
    | none => simp [elaborate, e] at h
    | some w =>
      rcases w with ⟨a, w⟩
      have hw := ih Γ ⟨a, w⟩ e
      cases a <;> simp_all [elaborate, expect, eraseTerm]
'''
for c in ['add','mul','pair']:
 s+=f'''  | {c} a b iha ihb =>
    cases ea : elaborate Γ a with
    | none => simp [elaborate, ea] at h
    | some va =>
      rcases va with ⟨ta, va⟩
      have ha := iha Γ ⟨ta, va⟩ ea
      cases eb : elaborate Γ b with
      | none => simp_all [elaborate, expect]
      | some vb =>
        rcases vb with ⟨tb, vb⟩
        have hb := ihb Γ ⟨tb, vb⟩ eb
'''
 s+=('        simp_all [elaborate, eraseTerm]\n' if c=='pair' else '        cases ta <;> cases tb <;> simp_all [elaborate, expect, eraseTerm]\n')
s+='''  | lam a t ih =>
    cases e : elaborate (a :: Γ) t with
    | none => simp [elaborate, e] at h
    | some w =>
      rcases w with ⟨b, w⟩
      have hw := ih (a :: Γ) ⟨b, w⟩ e
      simp_all [elaborate, eraseTerm]
  | app f t ihf iht =>
    cases ef : elaborate Γ f with
    | none => simp [elaborate, ef] at h
    | some vf =>
      rcases vf with ⟨tf, vf⟩
      have hf := ihf Γ ⟨tf, vf⟩ ef
      cases et : elaborate Γ t with
      | none => cases tf <;> simp_all [elaborate]
      | some vt =>
        rcases vt with ⟨tt, vt⟩
        have ht := iht Γ ⟨tt, vt⟩ et
        cases tf <;> simp_all [elaborate, expect, eraseTerm]
        rename_i dom cod
        by_cases e : tt = dom
        · subst tt; simp_all [eraseTerm]
        · simp [e] at h
  | cons a xs iha ihxs =>
    cases ea : elaborate Γ a with
    | none => simp [elaborate, ea] at h
    | some va =>
      rcases va with ⟨ta, va⟩
      have ha := iha Γ ⟨ta, va⟩ ea
      cases exs : elaborate Γ xs with
      | none => simp_all [elaborate]
      | some vxs =>
        rcases vxs with ⟨txs, vxs⟩
        have hxs := ihxs Γ ⟨txs, vxs⟩ exs
        cases txs <;> simp_all [elaborate, expect, eraseTerm]
        rename_i a
        by_cases e : a = ta
        · subst ta; simp_all [eraseTerm]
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
      cases txs <;> simp_all [elaborate]
      rename_i a
      cases eb : elaborate (a :: Γ) body with
      | none => simp_all
      | some vb =>
        rcases vb with ⟨tb, vb⟩
        have hb := ihb (a :: Γ) ⟨tb, vb⟩ eb
        simp_all [eraseTerm]
  | sum xs body ihxs ihb =>
    cases exs : elaborate Γ xs with
    | none => simp [elaborate, exs] at h
    | some vxs =>
      rcases vxs with ⟨txs, vxs⟩
      have hxs := ihxs Γ ⟨txs, vxs⟩ exs
      cases txs <;> simp_all [elaborate]
      rename_i a
      cases eb : elaborate (a :: Γ) body with
      | none => simp_all
      | some vb =>
        rcases vb with ⟨tb, vb⟩
        have hb := ihb (a :: Γ) ⟨tb, vb⟩ eb
        cases tb <;> simp_all [expect, eraseTerm]
  | ite c a b ihc iha ihb =>
    cases ec : elaborate Γ c with
    | none => simp [elaborate, ec] at h
    | some vc =>
      rcases vc with ⟨tc, vc⟩
      have hc := ihc Γ ⟨tc, vc⟩ ec
      cases tc <;> simp_all [elaborate, expect]
      cases ea : elaborate Γ a with
      | none => simp_all
      | some va =>
        rcases va with ⟨ta, va⟩
        have ha := iha Γ ⟨ta, va⟩ ea
        cases eb : elaborate Γ b with
        | none => simp_all
        | some vb =>
          rcases vb with ⟨tb, vb⟩
          have hb := ihb Γ ⟨tb, vb⟩ eb
          simp_all [expect]
          by_cases e : tb = ta
          · subst tb; simp_all [eraseTerm]
          · simp [e] at h

end Concise.NativeJointElaboration
'''
p.write_text(s)
