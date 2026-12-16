namespace Concise.Front.Scope
open Drk.Logicality.NativeArithmetic Drk.Logicality.NativeEquations
open ConstructiveScope ConstructiveTreeChecker ConstructiveTraceChecker ConstructiveSoundness

/-- Horner form as a property of a function. No equality between functions
    and no quotient by extensional equality is needed. -/
inductive Horner : (Nat → Nat) → Prop where
  | zero : Horner (fun _ => 0)
  | step (a : Nat) {f : Nat → Nat} : Horner f → Horner (fun x => a+x*f x)

theorem polyAdd {f g : Nat → Nat} (p : Horner f) (q : Horner g) :
    ∃ r, Horner r ∧ ∀ x, f x + g x = r x := by
  induction p generalizing g with
  | zero => exact ⟨g,q,fun _ => Nat.zero_add _⟩
  | @step a f p ih =>
    cases q with
    | zero => exact ⟨_,.step a p,fun _ => rfl⟩
    | @step b g q =>
      obtain ⟨r,h,e⟩ := ih q
      refine ⟨_,.step (a+b) h,?_⟩
      intro x
      change a+x*f x+(b+x*g x) = (a+b)+x*r x
      rw [← e,Nat.mul_add,← Nat.add_assoc, Nat.add_right_comm a, Nat.add_assoc]

theorem polyScale (a : Nat) {g : Nat → Nat} (q : Horner g) :
    ∃ r, Horner r ∧ ∀ x, a * g x = r x := by
  induction q with
  | zero => exact ⟨_,.zero,fun _ => rfl⟩
  | @step b g _ ih =>
    obtain ⟨r,h,e⟩ := ih
    refine ⟨_,.step (a*b) h,?_⟩
    intro x
    change a*(b+x*g x) = a*b+x*r x
    rw [← e,Nat.mul_add,← assoc, Nat.mul_comm a x, assoc]

theorem polyMul {f g : Nat → Nat} (p : Horner f) (q : Horner g) :
    ∃ r, Horner r ∧ ∀ x, f x * g x = r x := by
  induction p with
  | zero => exact ⟨_,.zero,fun _ => Nat.zero_mul _⟩
  | @step a f _ ih =>
    obtain ⟨r,h,e⟩ := ih
    obtain ⟨s,k,l⟩ := polyScale a q
    obtain ⟨t,m,d⟩ := polyAdd k (.step 0 h)
    refine ⟨t,m,?_⟩
    intro x
    change (a+x*f x)*g x = t x
    rw [← d,← l,plusTimes,assoc,Nat.zero_add,e]

theorem asPolynomial (ρ : Nat → Nat) (i : Nat) (a : ATerm) :
    ∃ f, Horner f ∧ ∀ x, evalNumber (Function.update ρ i x) a = f x := by
  induction a with
  | lit n => exact ⟨_,.step n .zero,fun _ => rfl⟩
  | ref j =>
    by_cases h : j=i
    · subst j
      refine ⟨_,.step 0 (.step 1 .zero),?_⟩
      intro x
      change Function.update ρ i x i = 0+x*1
      rw [Function.update_self,Nat.mul_one,Nat.zero_add]
    exact ⟨_,.step (ρ j) .zero,fun x => (show Function.update ρ i x j = ρ j from Function.update_of_ne h x ρ)⟩
  | plus a b u v =>
    obtain ⟨f,p,e⟩ := u
    obtain ⟨g,q,d⟩ := v
    obtain ⟨r,t,k⟩ := polyAdd p q
    exact ⟨r,t,fun x => (congrArg₂ Nat.add (e x) (d x)).trans (k x)⟩
  | times a b u v =>
    obtain ⟨f,p,e⟩ := u
    obtain ⟨g,q,d⟩ := v
    obtain ⟨r,t,k⟩ := polyMul p q
    exact ⟨r,t,fun x => (congrArg₂ Nat.mul (e x) (d x)).trans (k x)⟩

/-- Two comparisons have the same outcome. -/
def matching (u v w z : Nat) : Prop :=
  (u < v ∧ w < z) ∨ (u = v ∧ w = z) ∨ (v < u ∧ z < w)

theorem digitLt {a x u v : Nat} (b : Nat) (ha : a < x) (lt : u < v) :
    a+x*u < b+x*v := by
  rw [Nat.add_comm a]
  have r := Nat.add_lt_add_left ha (x*u)
  rw [← Nat.mul_succ] at r
  exact Nat.lt_of_lt_of_le r
    (Nat.le_trans (Nat.mul_le_mul_left x lt) (Nat.le_add_left _ b))

theorem liftDigits {a b x y u v w z : Nat}
    (ax : a < x) (ay : a < y) (bx : b < x) (by' : b < y) (h : matching u v w z) :
    matching (a+x*u) (b+x*v) (a+y*w) (b+y*z) := by
  rcases h with ⟨s,t⟩ | ⟨rfl,rfl⟩ | ⟨s,t⟩
  · exact .inl ⟨digitLt b ax s,digitLt b ay t⟩
  · rcases Nat.lt_trichotomy a b with lt|rfl|gt
    · exact .inl ⟨Nat.add_lt_add_right lt _,Nat.add_lt_add_right lt _⟩
    · exact .inr (.inl ⟨rfl,rfl⟩)
    exact .inr (.inr ⟨Nat.add_lt_add_right gt _,Nat.add_lt_add_right gt _⟩)
  exact .inr (.inr ⟨digitLt a bx s,digitLt a by' t⟩)

theorem lowDigit {a x t : Nat} (h : a + 1*t < x) : a < x ∧ t < x := by
  rw [Nat.one_mul] at h
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h,Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h⟩

theorem sameOrder {f g : Nat → Nat} (p : Horner f) (q : Horner g) (x y : Nat)
    (ax : f 1 < x) (ay : f 1 < y) (bx : g 1 < x) (by' : g 1 < y) :
    matching (f x) (g x) (f y) (g y) := by
  induction p generalizing g with
  | zero =>
    induction q with
    | zero => exact .inr (.inl ⟨rfl,rfl⟩)
    | @step b g _ ih =>
      obtain ⟨u,v⟩ := lowDigit bx
      obtain ⟨w,z⟩ := lowDigit by'
      exact liftDigits ax ay u w (ih v z)
  | @step a f _ ih =>
    obtain ⟨u,v⟩ := lowDigit ax
    obtain ⟨w,z⟩ := lowDigit ay
    cases q with
    | zero => exact liftDigits u w bx by' (ih .zero v z bx by')
    | @step b g q =>
      obtain ⟨c,d⟩ := lowDigit bx
      obtain ⟨j,k⟩ := lowDigit by'
      exact liftDigits u w c j (ih q v z d k)

theorem compareTerms (ρ : Nat → Nat) (i : Nat) (a b : ATerm) (x y : Nat)
    (hx : evalNumber (Function.update ρ i 1) a + evalNumber (Function.update ρ i 1) b < x)
    (hy : evalNumber (Function.update ρ i 1) a + evalNumber (Function.update ρ i 1) b < y) :
    let U := evalNumber (Function.update ρ i x)
    let V := evalNumber (Function.update ρ i y)
    (U a = U b ↔ V a = V b) ∧ (U b ≤ U a ↔ V b ≤ V a) := by
  obtain ⟨f,p,e⟩ := asPolynomial ρ i a
  obtain ⟨g,q,d⟩ := asPolynomial ρ i b
  intro U V
  unfold U V
  rw [e,d,e,d]
  rw [e,d] at hx hy
  have ok := sameOrder p q x y (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hx)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hy)
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hx)
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hy)
  rcases ok with ⟨s,t⟩|⟨s,t⟩|⟨s,t⟩
  · exact ⟨⟨fun h => (Nat.ne_of_lt s h).elim,fun h => (Nat.ne_of_lt t h).elim⟩,
      ⟨fun h => (Nat.not_lt_of_ge h s).elim,fun h => (Nat.not_lt_of_ge h t).elim⟩⟩
  · exact ⟨⟨fun _ => t,fun _ => s⟩,⟨fun _ => Nat.le_of_eq t.symm,fun _ => Nat.le_of_eq s.symm⟩⟩
  exact ⟨⟨fun h => (Nat.ne_of_gt s h).elim,fun h => (Nat.ne_of_gt t h).elim⟩,
      ⟨fun _ => Nat.le_of_lt t,fun _ => Nat.le_of_lt s⟩⟩

inductive Algebraic : NFormula → Prop where
  | equal (a b : ATerm) : Algebraic (.equal a b)
  | notEqual (a b : ATerm) : Algebraic (.neg (.equal a b))
  | notLess (k : Nat) (a b : ATerm)
      (ha : k ∉ ConstructiveScope.termRegisters a) (hb : k ∉ ConstructiveScope.termRegisters b) :
      Algebraic (.neg (lessAt k a b))
  | conj {a b : NFormula} : Algebraic a → Algebraic b → Algebraic (.conj a b)
  | disj {a b : NFormula} : Algebraic a → Algebraic b → Algebraic (.disj a b)

theorem algebraicRow {φ : NFormula} (h : Algebraic φ) : scFin_Row φ := by
  induction h with
  | equal a b => exact .equal _ _
  | notEqual a b => exact .notEqual _ _
  | notLess k a b ha hb => exact .notLess _ _ _ ha hb
  | conj _ _ f g => exact .conj f g
  | disj _ _ f g => exact .disj f g

/-- Read all terms at the chosen assignment, including the displayed
    operands of tests encoded via negation and an existential. -/
def weight (ρ : Nat → Nat) : NFormula → Nat
  | .equal a b => evalNumber ρ a + evalNumber ρ b
  | .conj a b | .disj a b => weight ρ a + weight ρ b
  | .neg a | .existsReg _ a => weight ρ a

theorem algebraicTail (ρ : Nat → Nat) (i : Nat) {φ : NFormula} (h : Algebraic φ)
    (x y : Nat) (hx : weight (Function.update ρ i 1) φ < x)
    (hy : weight (Function.update ρ i 1) φ < y) :
    numberFormula (Function.update ρ i x) φ ↔ numberFormula (Function.update ρ i y) φ := by
  induction h with
  | equal a b => exact (compareTerms ρ i a b x y hx hy).1
  | notEqual a b => exact not_congr (compareTerms ρ i a b x y hx hy).1
  | notLess k a b ha hb =>
    let σ := Function.update ρ i 1
    have le : evalNumber σ a + evalNumber σ b ≤ weight σ (.neg (lessAt k a b)) :=
      Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ (σ k)) (Nat.le_add_right _ 1)) _
    exact (scFin_guard _ k a b ha hb).trans
      ((compareTerms ρ i a b x y (Nat.lt_of_le_of_lt le hx) (Nat.lt_of_le_of_lt le hy)).2.trans
        (scFin_guard _ k a b ha hb).symm)
  | @conj a b _ _ f g | @disj a b _ _ f g =>
    let σ := Function.update ρ i 1
    have u := Nat.le_add_right (weight σ a) (weight σ b)
    have v := Nat.le_add_left (weight σ b) (weight σ a)
    have l := f (Nat.lt_of_le_of_lt u hx) (Nat.lt_of_le_of_lt u hy)
    have r := g (Nat.lt_of_le_of_lt v hx) (Nat.lt_of_le_of_lt v hy)
    first | exact and_congr l r | exact or_congr l r

/-- Unbounded search for an algebraic test needs only a finite prefix. -/
theorem polynomialSearch (ρ : Nat → Nat) (i : Nat) {φ : NFormula} (h : Algebraic φ) :
    scFin_any (weight (Function.update ρ i 1) φ + 1)
      (fun n => scFin_eval (Function.update ρ i n) φ) = true ↔
      numberFormula ρ (.existsReg i φ) := by
  let B := weight (Function.update ρ i 1) φ + 1
  refine (scFin_some _ _).trans ?_
  have eq (n : Nat) := scFin_eval_iff (algebraicRow h) (Function.update ρ i n)
  constructor
  · rintro ⟨n,_,yes⟩
    exact ⟨n,(eq n).mp yes⟩
  rintro ⟨n,t⟩
  rcases Nat.le_total n B with lo | hi
  · exact ⟨n,lo,(eq n).mpr t⟩
  exact ⟨B,Nat.le.refl,(eq B).mpr ((algebraicTail ρ i h n B hi (Nat.lt_succ_self _)).mp t)⟩

/-- Grammar of proof construction. Only the rows directly below a
    negative bounded quantifier require local stability. -/
inductive Ready : NFormula → Prop where
  | previous {φ : NFormula} : scFin_Wide φ → Ready φ
  | conj {a b : NFormula} : Ready a → Ready b → Ready (.conj a b)
  | disj {a b : NFormula} : Ready a → Ready b → Ready (.disj a b)
  | existsReg (i : Nat) {a : NFormula} : Ready a → Ready (.existsReg i a)
  | bounded (i k : Nat) (b : ATerm) {a : NFormula} (ne : k ≠ i)
      (hi : i ∉ ConstructiveScope.termRegisters b) (hk : k ∉ ConstructiveScope.termRegisters b) :
      Ready a → (∀ σ, (¬¬ numberFormula σ a) → numberFormula σ a) → Ready (boundedAt i k b a)

theorem readySupport {φ : NFormula} (h : Ready φ) : Supported φ := by
  induction h with
  | previous h => exact scFin_supported h
  | conj _ _ f g => exact .conj f g
  | disj _ _ f g => exact .disj f g
  | existsReg i _ f => exact .existsReg i f
  | bounded i k b ne hi hk _ _ f => exact .bounded i k b ne hi hk f

theorem readySub {φ : NFormula} (h : Ready φ) (j n : Nat) :
    Ready (substituteNFormula j n φ) := by
  induction h with
  | previous h => exact .previous (scFin_wide_sub h j n)
  | conj ha hb iha ihb => exact .conj iha ihb
  | disj ha hb iha ihb => exact .disj iha ihb
  | existsReg i h ih =>
    rw [scClean_bind]
    by_cases hij : i = j
    · rw [if_pos hij]
      exact .existsReg i h
    rw [if_neg hij]
    exact .existsReg i ih
  | @bounded i k bound row hik hi hk h stable ih =>
    have lift (σ : Nat → Nat) (nn : ¬¬ numberFormula σ (substituteNFormula j n row)) :
        numberFormula σ (substituteNFormula j n row) := by
      have eq := formula_substitution σ j n row
      exact eq.mpr (stable _ (fun no => nn (fun t => no (eq.mp t))))
    change Ready (.neg (substituteNFormula j n (.existsReg i
      (.conj (.neg (lessAt k bound (.ref i))) (.neg row)))))
    rw [scClean_bind]
    by_cases hij : i = j
    · rw [if_pos hij]
      exact .bounded i k bound hik hi hk h stable
    rw [if_neg hij]
    change Ready (.neg (.existsReg i (.conj
      (.neg (substituteNFormula j n (lessAt k bound (.ref i))))
      (.neg (substituteNFormula j n row)))))
    by_cases hkj : k = j
    · unfold lessAt
      rw [scClean_bind,if_pos hkj]
      exact .bounded i k bound hik hi hk ih lift
    rw [scClean_subLess hkj,scClean_ref,if_neg hij]
    exact .bounded i k _ hik (scClean_keep hi j n) (scClean_keep hk j n) ih lift

theorem readyDerivation (ρ : Nat → Nat)
    (φ : NFormula) (hs : Ready φ) (hc : ConstructiveScope.formulaRegisters φ = [])
    (ht : numberFormula ρ φ) : ∃ p : TraceProof, infer p = some φ := by
  suffices gen : ∀ n ψ, formulaNodes ψ = n → Ready ψ → ConstructiveScope.formulaRegisters ψ = [] →
      numberFormula ρ ψ → (∃ p : TraceProof, infer p = some ψ) from
    gen _ φ rfl hs hc ht
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih ψ hn hs hc ht
  subst n
  cases hs with
  | previous old => exact scFin_derivation ρ _ old hc ht
  | @conj a b ha hb =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := ConstructiveScope.formulaRegisters a) (ys := ConstructiveScope.formulaRegisters b) hc
    obtain ⟨pa,ea⟩ := ih _ (Nat.lt_succ_of_le (Nat.le_add_right (formulaNodes a) (formulaNodes b)))
      a rfl ha ca ht.1
    obtain ⟨pb,eb⟩ := ih _ (Nat.lt_succ_of_le (Nat.le_add_left (formulaNodes b) (formulaNodes a)))
      b rfl hb cb ht.2
    exact ⟨.conj pa pb,by rw [infer_conj,ea,eb]; rfl⟩
  | @disj a b ha hb =>
    obtain ⟨ca,cb⟩ := scClean_nil (xs := ConstructiveScope.formulaRegisters a) (ys := ConstructiveScope.formulaRegisters b) hc
    cases ht with
    | inl g =>
      obtain ⟨pa,ea⟩ := ih _ (Nat.lt_succ_of_le (Nat.le_add_right (formulaNodes a) (formulaNodes b)))
        a rfl ha ca g
      exact ⟨.disjLeft pa b,by rw [infer_left,ea]; rfl⟩
    | inr g =>
      obtain ⟨pb,eb⟩ := ih _ (Nat.lt_succ_of_le (Nat.le_add_left (formulaNodes b) (formulaNodes a)))
        b rfl hb cb g
      exact ⟨.disjRight a pb,by rw [infer_right,eb]; rfl⟩
  | @existsReg i body h =>
    obtain ⟨j,hj⟩ := ht
    have cs := (formulaRegisters_substitute_clean i j body).trans hc
    have ts := (formula_substitution ρ i j body).mpr hj
    obtain ⟨p,e⟩ := ih _ (Nat.lt_succ_self (formulaNodes body)) _ (formulaNodes_substitute_clean i j body)
      (readySub h i j) cs ts
    refine ⟨.existsIntro i j body p,?_⟩
    rw [infer_exists,e]
    exact if_pos (Eq.refl (substituteNFormula i j body))
  | @bounded i k b row hik hi hk hs stable =>
    obtain ⟨cb,cr⟩ := scClean_nil ((scClean_boundRegs row hik hi hk).symm.trans hc)
    let B := evalNumber ρ b
    have hb : closedValue b = some B := closedValue_of_registers_nil_clean ρ b cb
    have smaller : formulaNodes row < formulaNodes (boundedAt i k b row) := by
      have g := Nat.le_add_left (formulaNodes row + 1) (formulaNodes (.neg (lessAt k b (.ref i))))
      exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt g))
    have each (j : Nat) (hj : j < B+1) :
        (∃ p : TraceProof, infer p = some (substituteNFormula i j row)) := by
      have cs := (formulaRegisters_substitute_clean i j row).trans cr
      have sub := readySub hs i j
      have nn := scClean_boundElim ρ i k b row B hb hik ht j (Nat.le_of_lt_succ hj)
      have t := (formula_substitution ρ i j row).mpr (stable _ nn)
      exact ih _ smaller _ (formulaNodes_substitute_clean i j row) sub cs t
    obtain ⟨children,len,check⟩ := children_from_derivations i row 0 (B+1)
      (fun j hj => by rw [Nat.zero_add]; exact each j hj)
    refine ⟨.bounded i k b row children,?_⟩
    rw [infer_bounded,hb]
    change (if k ≠ i ∧ children.length = B+1 ∧ checkChildren i row 0 children = true
      then some (boundedAt i k b row) else none) = _
    exact if_pos ⟨hik,len,check⟩

/-- Closed under repeated bounded tests. The decision is for arithmetic
    truth at any assignment, not for the existence of proof codes. -/
def Testable (φ : NFormula) : Prop :=
  Ready φ ∧ ∀ σ, numberFormula σ φ ∨ ¬ numberFormula σ φ

theorem finiteTest {φ : NFormula} (h : scFin_Row φ) : Testable φ := by
  refine ⟨.previous (scFin_widen h),fun σ => ?_⟩
  by_cases yes : scFin_eval σ φ = true
  · exact .inl ((scFin_eval_iff h σ).mp yes)
  exact .inr (fun t => yes ((scFin_eval_iff h σ).mpr t))

theorem polynomialTest {φ : NFormula} (h : Algebraic φ) (j : Nat) :
    Testable (.existsReg j φ) := by
  refine ⟨.previous (.existsReg j (scFin_widen (algebraicRow h))),fun σ => ?_⟩
  by_cases yes : scFin_any (weight (Function.update σ j 1) φ + 1)
      (fun n => scFin_eval (Function.update σ j n) φ) = true
  · exact .inl ((polynomialSearch σ j h).mp yes)
  exact .inr (fun t => yes ((polynomialSearch σ j h).mpr t))

theorem compoundTests {a b : NFormula} (u : Testable a) (v : Testable b) :
    Testable (.conj a b) ∧ Testable (.disj a b) := by
  refine ⟨⟨.conj u.1 v.1,fun σ => ?_⟩,⟨.disj u.1 v.1,fun σ => ?_⟩⟩
  · rcases u.2 σ with x|x
    · rcases v.2 σ with y|y
      · exact .inl ⟨x,y⟩
      exact .inr (fun h => y h.2)
    exact .inr (fun h => x h.1)
  rcases u.2 σ with x|x
  · exact .inl (.inl x)
  rcases v.2 σ with y|y
  · exact .inl (.inr y)
  exact .inr (fun h => Or.elim h x y)

theorem universalTest {φ : NFormula} (h : Testable φ) (i k : Nat) (b : ATerm)
    (ne : k ≠ i) (hi : i ∉ ConstructiveScope.termRegisters b)
    (hk : k ∉ ConstructiveScope.termRegisters b) :
    Testable (boundedAt i k b φ) := by
  have st (σ : Nat → Nat) (nn : ¬¬ numberFormula σ φ) := (h.2 σ).resolve_right nn
  refine ⟨.bounded i k b ne hi hk h.1 st,fun σ => ?_⟩
  let P (j : Nat) := numberFormula (Function.update σ i j) φ
  have go (m : Nat) : (∀ j, j ≤ m → P j) ∨ (∃ j, j ≤ m ∧ ¬ P j) := by
    induction m with
    | zero =>
      rcases h.2 (Function.update σ i 0) with yes|no
      · exact .inl (fun j le => (Nat.eq_zero_of_le_zero le).symm ▸ (show P 0 from yes))
      exact .inr ⟨0,Nat.le.refl,no⟩
    | succ m ih =>
      rcases ih with all|⟨j,le,no⟩
      · rcases h.2 (Function.update σ i (m+1)) with yes|no
        · left
          intro j le
          rcases Nat.eq_or_lt_of_le le with eq|lt
          · subst j
            exact yes
          exact all j (Nat.le_of_lt_succ lt)
        exact .inr ⟨_,Nat.le.refl,no⟩
      exact .inr ⟨_,Nat.le.step le,no⟩
  have eq := scFin_bound σ i k b φ ne hi hk
  rcases go (evalNumber σ b) with all|⟨j,le,no⟩
  · exact .inl (eq.mpr (fun j le d => d (all j le)))
  exact .inr (fun t => (eq.mp t j le) no)

/-- Explicitly guarded search can have any testable body. In particular
    the finite quantifiers can alternate above unguarded algebraic searches. -/
theorem guardedTest {φ : NFormula} (h : Testable φ) (i k : Nat) (b : ATerm)
    (ne : k ≠ i) (hi : i ∉ ConstructiveScope.termRegisters b)
    (hk : k ∉ ConstructiveScope.termRegisters b) :
    Testable (.existsReg i (.conj (.neg (lessAt k b (.ref i))) φ)) := by
  refine ⟨.existsReg i (.conj (.previous (.notLess _ _ _ hk (scFin_ref ne))) h.1),fun σ => ?_⟩
  let P (j : Nat) := numberFormula (Function.update σ i j) φ
  have go (m : Nat) : (∀ j, j ≤ m → ¬ P j) ∨ (∃ j, j ≤ m ∧ P j) := by
    induction m with
    | zero =>
      rcases h.2 (Function.update σ i 0) with yes|no
      · exact .inr ⟨0,Nat.le.refl,yes⟩
      exact .inl (fun j le => (Nat.eq_zero_of_le_zero le).symm ▸ (show ¬ P 0 from no))
    | succ m ih =>
      rcases ih with all|⟨j,le,yes⟩
      · rcases h.2 (Function.update σ i (m+1)) with yes|no
        · exact .inr ⟨_,Nat.le.refl,yes⟩
        left
        intro j le
        rcases Nat.eq_or_lt_of_le le with eq|lt
        · subst j
          exact no
        exact all j (Nat.le_of_lt_succ lt)
      exact .inr ⟨_,Nat.le.step le,yes⟩
  have limit (j : Nat) := scFin_limit σ i j k b ne hi hk
  rcases go (evalNumber σ b) with all|⟨j,le,yes⟩
  · exact .inr (fun ⟨j,g,t⟩ => all j ((limit j).mp g) t)
  exact .inl ⟨j,(limit j).mpr le,yes⟩

def readyOutput (φ : NFormula) (hc : formulaClosed φ = true)
    (h : Ready φ) (ρ : Nat → Nat) (t : numberFormula ρ φ) : scOne_output φ :=
  scOne_run φ (readyDerivation ρ φ h ((scClean_closed φ).mp hc) t)

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times Numeral)
open Growth Release Temperature

variable {X : Type} {K : X → X → X → Prop} {e f o : X}

theorem readyContact (r : ReturnsAt K e f o) (φ : NFormula) (hc : formulaClosed φ = true)
    (h : Ready φ) (ρ : Nat → Nat) (t : numberFormula ρ φ) :
    representedRow (Links K) e f o (scOne_bit φ) ∧
    ∃ y, compactHit (row (scOne_bit φ)) y ∧ Nonempty (scOne_output φ) := by
  let out := readyOutput φ hc h ρ t
  have eq := (exactOutput φ (partner out.val.1)).mpr ⟨out,Setoid.refl _⟩
  exact ⟨realizeHit r _ (hitRead eq),_,eq,⟨out⟩⟩

/-- A family beyond the previous guarded fragment. The requested roots
    can be arbitrarily large even at the zero outer bound. -/
def squaresAt (m r : Nat) : NFormula :=
  boundedAt 0 1 (.lit m) (.existsReg 2 (.equal (.times (.ref 2) (.ref 2))
    (.times (.plus (.ref 0) (.lit r)) (.plus (.ref 0) (.lit r)))))

theorem squareTest (m r : Nat) :
    Testable (squaresAt m r) ∧ ¬ scFin_Wide (squaresAt m r) ∧
      formulaClosed (squaresAt m r) = true ∧ ∀ ρ, numberFormula ρ (squaresAt m r) := by
  refine ⟨universalTest (polynomialTest (.equal _ _) 2) 0 1 (.lit m) (Nat.succ_ne_self _)
    List.not_mem_nil List.not_mem_nil,?_,rfl,?_⟩
  · intro h
    cases h with
    | bounded i k b ne hi hk f => cases f
  intro ρ
  apply (scFin_bound ρ 0 1 (.lit m) _ (Nat.succ_ne_self _) List.not_mem_nil List.not_mem_nil).mpr
  intro j _ deny
  apply deny
  refine ⟨j+r,?_⟩
  let σ := Function.update ρ 0 j
  let τ := Function.update σ 2 (j+r)
  have x : τ 2 = j+r := Function.update_self _ _ _
  have y : τ 0 = j := (Function.update_of_ne (show 0 ≠ (2:Nat) by decide)
      (j+r) σ).trans (Function.update_self _ _ _)
  change τ 2 * τ 2 = (τ 0+r)*(τ 0+r)
  rw [x,y]

def squareOutput (m r : Nat) : scOne_output (squaresAt m r) :=
  let h := squareTest m r
  readyOutput _ h.2.2.1 h.1.1 (fun _ => 0) (h.2.2.2 _)

/-- A single stage of actual growth must pass every numeral satisfying
    the row. This asks only for a bound. The condition also applies to empty rows. -/
def passed (K : X → X → X → Prop) (e f : X) (i : Nat) (φ : NFormula) : Prop :=
  ∃ s y, Growth.Stage K s y ∧ ∀ n x, Numeral (Links K) e f n x →
    scOne_hit i φ n → NormLess (Links K) e x y

theorem passedIff (r : ReturnsAt K e f o) (i : Nat) (φ : NFormula) :
    passed K e f i φ ↔ ∃ N, ∀ n, scOne_hit i φ n → n < N := by
  obtain ⟨p,anc,_,_⟩ := geometry r
  constructor
  · rintro ⟨s,y,sy,all⟩
    obtain ⟨_,_,mx⟩ := History.stage_max r s
    have mk := (mx y sy).1
    have num : ∃ N, Numeral (Links K) e f N y := by
      apply mk (fun t => ∃ N, Numeral (Links K) e f N t)
      · exact fun z hz => ⟨0,hz⟩
      rintro a b ⟨n,h⟩ inc
      exact ⟨n+1,a,h,(p.incidence.projective_plus p.moves _ _ _).mp inc⟩
    obtain ⟨N,ny⟩ := num
    refine ⟨N,fun n hit => ?_⟩
    obtain ⟨x,num,_⟩ := index_value p n
    exact (index_order p anc num ny).mp (all _ _ num hit)
  rintro ⟨N,cap⟩
  obtain ⟨x,num,mk,_⟩ := index_value p N
  obtain ⟨s,cross⟩ := Release.crosses r mk
  have full := datum_full r.datum
  obtain ⟨L,l,_⟩ := MatchesAll.member full (r.1.1 o)
  obtain ⟨y,sy,lt,_⟩ := cross (Growth.Stage K) ⟨o,p.origin⟩
    (fun _ a b sa out => Or.inr ⟨a,a,sa,sa,(MatchesAll.same full l a a b).mpr (out L l)⟩)
  refine ⟨s,y,sy,fun n z nz hit => ?_⟩
  exact norm_strict_right p anc (index_le p anc nz num (Nat.le_of_lt (cap n hit))) lt

/-- Sparse polynomial rows always have a common stage. No
    nonvanishing or prior witness of truth is used. -/
theorem polynomialPassed (r : ReturnsAt K e f o) (i : Nat) {φ : NFormula}
    (h : Algebraic φ) (u : scOne_unique (scOne_hit i φ)) : passed K e f i φ := by
  let ρ := fun _ : Nat => 0
  let N := weight (Function.update ρ i 1) φ + 1
  apply (passedIff r i φ).mpr
  refine ⟨N,fun n hit => Nat.lt_of_not_ge fun le => ?_⟩
  have t : scOne_hit i φ (n+1) :=
    (algebraicTail ρ i h n (n+1) le (Nat.le.step le)).mp hit
  exact Nat.succ_ne_self n (u _ _ t hit)

/-- The remaining condition concerns arithmetic on returned numeral
    labels. It contains neither proof search nor proof-code masks. -/
def stageRows (K : X → X → X → Prop) (e f : X) : Prop :=
  ∀ i φ, scFin_Row φ → ConstructiveScope.formulaRegisters (.existsReg i φ) = [] →
    scOne_unique (scOne_hit i φ) → (¬ ∀ n, ¬ scOne_hit i φ n) → passed K e f i φ

theorem stagesExact (r : ReturnsAt K e f o) :
    scOne_complete ↔ stageRows K e f := by
  refine scOne_exact.trans ?_
  constructor
  · intro all i φ h c uniq live
    obtain ⟨j,t⟩ := all i φ h c uniq live
    apply (passedIff r i φ).mpr
    exact ⟨j+1,fun n hit => Nat.lt_succ_of_le (Nat.le_of_eq (uniq _ _ hit t))⟩
  intro stages i φ h c uniq live
  obtain ⟨N,cap⟩ := (passedIff r i φ).mp (stages i φ h c uniq live)
  let b := fun n => scFin_eval (Function.update (fun _ => 0) i n) φ
  have eq (n : Nat) : b n = true ↔ scOne_hit i φ n := scFin_eval_iff h _
  by_cases seen : scFin_any N b = true
  · obtain ⟨n,_,hit⟩ := (scFin_some _ _).mp seen
    exact ⟨n,(eq n).mp hit⟩
  exact (live fun n hit => seen ((scFin_some _ _).mpr
    ⟨n,Nat.le_of_lt (cap n hit),(eq n).mpr hit⟩)).elim

theorem stagesChart (r : ReturnsAt K e f o) :
    stageRows K e f ↔ chartSearch (Links K) e f o :=
  (stagesExact r).symm.trans (scOne_return_exact.trans (chartExact r))

theorem algebraicCases {φ : NFormula} (h : scFin_Row φ) :
    Algebraic φ ∨ ¬ Algebraic φ := by
  induction h with
  | equal a b => exact .inl (.equal a b)
  | notEqual a b => exact .inl (.notEqual a b)
  | notLess k a b ha hb => exact .inl (.notLess k a b ha hb)
  | conj _ _ f g =>
    rcases f with a | na
    · rcases g with b | nb
      · exact .inl (.conj a b)
      exact .inr (by intro t; cases t with | conj _ b => exact nb b)
    exact .inr (by intro t; cases t with | conj a _ => exact na a)
  | disj _ _ f g =>
    rcases f with a | na
    · rcases g with b | nb
      · exact .inl (.disj a b)
      exact .inr (by intro t; cases t with | disj _ b => exact nb b)
    exact .inr (by intro t; cases t with | disj a _ => exact na a)
  | guarded _ _ _ _ _ _ _ _ => exact .inr (by intro t; cases t)
  | bounded _ _ _ _ _ _ _ _ => exact .inr (by intro t; cases t)

/-- Only rows containing genuine bounded tests remain in this criterion.
    No additional language of proof codes occurs. -/
def stageResidual (K : X → X → X → Prop) (e f : X) : Prop :=
  ∀ i φ, scFin_Row φ → ¬ Algebraic φ →
    ConstructiveScope.formulaRegisters (.existsReg i φ) = [] →
    scOne_unique (scOne_hit i φ) → (¬ ∀ n, ¬ scOne_hit i φ n) → passed K e f i φ

theorem residualExact (r : ReturnsAt K e f o) :
    scOne_complete ↔ stageResidual K e f := by
  refine (stagesExact r).trans ?_
  constructor
  · exact fun all i φ h _ => all i φ h
  intro rest i φ h hc u live
  rcases algebraicCases h with a|na
  · exact polynomialPassed r i a u
  exact rest i φ h na hc u live

theorem residualChart (r : ReturnsAt K e f o) :
    stageResidual K e f ↔ chartSearch (Links K) e f o :=
  (residualExact r).symm.trans ((stagesExact r).trans (stagesChart r))

end Concise.Front.Scope
