/- The archived helper's binder telescope is left intact.
   Only its final equality of propositions changes to a biconditional. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
set_option linter.all false
set_option genInjectivity false

namespace HelperSyntax
open Lean Elab Term

def asIff : Expr → Expr
  | .forallE x t b info => .forallE x t (asIff b) info
  | e => mkApp2 (mkConst ``Iff) e.appFn!.appArg! e.appArg!

elab "helperIff% " n:ident : term => do
  let info ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo n)
  return asIff (info.type.instantiateLevelParams info.levelParams
    ([Level.param `u_1, Level.param `u_2].take info.levelParams.length))
end HelperSyntax

attribute [-instance] GroupWithZero.toDivisionMonoid
namespace Concise.HelperLogic
universe u_1 u_2
open Drk.Logicality.NativeArithmetic
open ConstructiveScope

theorem notOneZero {G : Type u_1} [GroupWithZero G] : (1:G) ≠ 0 := by
  intro collapse
  obtain ⟨x,y,ne⟩ := Nontrivial.exists_pair_ne (α := G)
  have bot (a : G) : a = 0 :=
    (MulOneClass.one_mul a).symm.trans ((congrArg (fun b => b*a) collapse).trans
      (MulZeroClass.zero_mul a))
  exact ne ((bot x).trans (bot y).symm)

theorem invNZ {G : Type u_1} [GroupWithZero G] {x : G} (nx : x ≠ 0) : x⁻¹ ≠ 0 := by
  intro z
  exact notOneZero ((GroupWithZero.mul_inv_cancel x nx).symm.trans
    ((congrArg (fun b => x*b) z).trans (MulZeroClass.mul_zero _)))

theorem mulNZ {G : Type u_1} [GroupWithZero G] {x y : G}
    (nx : x ≠ 0) (ny : y ≠ 0) : x*y ≠ 0 := by
  intro z
  apply nx
  calc
    x = x * 1 := (MulOneClass.mul_one _).symm
    _ = x * (y * y⁻¹) := congrArg _ (GroupWithZero.mul_inv_cancel _ ny).symm
    _ = x*y*y⁻¹ := (Semigroup.mul_assoc _ _ _).symm
    _ = 0 := (congrArg (fun b => b*y⁻¹) z).trans (MulZeroClass.zero_mul _)

theorem natZpowNZ {G : Type u_1} [GroupWithZero G] {x : G} (nx : x ≠ 0)
    (n : Nat) : x ^ (Int.ofNat n) ≠ 0 := by
  induction n with
  | zero => exact fun z => notOneZero ((DivInvMonoid.zpow_zero' x).symm.trans z)
  | succ n ih => exact fun z => mulNZ ih nx ((DivInvMonoid.zpow_succ' n x).symm.trans z)


theorem logic01 : helperIff% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_1 := fun {_} [_] [_] [_] => ⟨NeZero.ne _, False.elim⟩
theorem logic02 : helperIff% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_2 := fun {_} [_] [_] [_] => ⟨NeZero.ne _, False.elim⟩
theorem logic03 : helperIff% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_3 := fun {_} [_] [_] [_] => ⟨NeZero.ne _, False.elim⟩
theorem logic04 : helperIff% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_4 := by
  intro M _ _ _ a b ha hb
  exact ⟨fun z => (NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero z).elim ha hb,False.elim⟩

theorem logic05 : helperIff% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_5 := by
  intro M _ a _ n ha
  exact ⟨fun z => ha (IsReduced.eq_zero _ ⟨n,z⟩),False.elim⟩

theorem logic06 : helperIff% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_6 := by
  intro M _ a n ha
  refine ⟨?_,False.elim⟩
  cases n with
  | ofNat n => exact natZpowNZ ha n
  | negSucc n =>
    exact fun z => invNZ (natZpowNZ ha n.succ) ((DivInvMonoid.zpow_neg' n a).symm.trans z)

theorem logic07 : helperIff% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_7 := by
  intro R _ _ n
  refine ⟨?_,False.elim⟩
  intro z
  have hz : (n.succ : R) = ((0:Nat) : R) :=
    (AddMonoidWithOne.natCast_succ n).trans (z.trans AddMonoidWithOne.natCast_zero.symm)
  exact Nat.noConfusion (CharZero.cast_injective hz)

theorem logic08 : helperIff% Concise.BisectorDescent.focusDomain_rescaling._simp_1_2 := by
  intro M _ _ a b
  exact ⟨fun ne => ⟨fun h => ne ((congrArg (fun x => x*b) h).trans (MulZeroClass.zero_mul _)),
      fun h => ne ((congrArg (fun x => a*x) h).trans (MulZeroClass.mul_zero _))⟩,
    fun h z => (NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero z).elim h.1 h.2⟩

theorem logic09 : helperIff% Concise.BisectorDescent.focusDomain_rescaling._simp_1_3 := by
  intro R _ _ x
  have zero : star (0:R) = 0 := by
    have hz : star (star (0:R) + 0) = star (star (0:R)) :=
      congrArg star (AddZeroClass.add_zero _)
    rw [star_add,star_involutive,AddZeroClass.zero_add] at hz
    exact hz
  exact ⟨fun ne h => ne ((congrArg star h).trans zero),
    fun ne h => ne ((star_involutive x).symm.trans ((congrArg star h).trans zero))⟩

theorem logic10 : helperIff% Concise.CompatibleCertificate.Expr.join.injEq := by
  intro a b c d
  exact ⟨CompatibleCertificate.Expr.join.inj,fun h => congrArg₂ _ h.1 h.2⟩
theorem logic11 : helperIff% Concise.CompatibleCertificate.Expr.meet.injEq := by
  intro a b c d
  exact ⟨CompatibleCertificate.Expr.meet.inj,fun h => congrArg₂ _ h.1 h.2⟩
theorem logic12 : helperIff% Concise.CompatibleCertificate.Expr.select.injEq := by
  intro a b
  exact ⟨CompatibleCertificate.Expr.select.inj,congrArg _⟩

theorem logic13 : helperIff% Concise.CompatibleCertificate.atomEquality_meaning._simp_1_2 := CompatibleCertificate.polarity_meaning_clean
theorem logic14 : helperIff% Concise.CompatibleCertificate.equalityFormula_meaning._simp_1_2 := CompatibleCertificate.atomEquality_meaning_clean

theorem logic15 : helperIff% Concise.CompatibleLogic.coordinateSubspace_empty._simp_1_2 := by
  intro p α h
  exact ⟨fun f => h.elim f,fun v _ => v⟩

theorem logic16 : helperIff% Concise.ConstructiveScope.closedValue_of_registers_nil._simp_1_1 := by
  intro α p q
  cases p with
  | nil => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | cons a p => exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩

theorem logic17 : helperIff% Concise.ConstructiveScope.formula_mem_legacy._simp_1_10 := mem_removeRegister

theorem logic18 : helperIff% Concise.ConstructiveScope.formula_mem_legacy._simp_1_7 := by
  intro α a s t
  induction s with
  | nil => exact ⟨fun h => .inr h,fun h => h.elim (fun no => (List.not_mem_nil no).elim) id⟩
  | cons b s ih =>
    constructor
    · intro m
      cases m with
      | head => exact .inl (.head _)
      | tail _ g => exact (ih.mp g).imp (fun h => .tail _ h) id
    rintro (m|m)
    · cases m with
      | head => exact .head _
      | tail _ g => exact .tail _ (ih.mpr (.inl g))
    exact .tail _ (ih.mpr (.inr m))

theorem logic19 : helperIff% Concise.ConstructiveScope.substituteA_of_not_mem._simp_1_2 := by
  intro p q
  exact ⟨fun h => ⟨fun x => h (.inl x),fun x => h (.inr x)⟩,fun h v => v.elim h.1 h.2⟩

theorem logic20 : helperIff% Concise.ConstructiveScope.supported_of_check._simp_1_2 := not_member_iff
theorem logic21 : helperIff% Concise.ConstructiveScope.term_mem_legacy._simp_1_6 := fun {_} {_} => ⟨List.not_mem_nil,False.elim⟩

theorem logic22 : helperIff% Concise.ConstructiveScope.term_mem_legacy._simp_1_8 := by
  intro α a b
  constructor
  · intro h
    cases h with
    | head => rfl
    | tail _ v => exact (List.not_mem_nil v).elim
  rintro rfl
  exact .head _


theorem logic23forward {α : Sort u_1} {β : α → Sort u_2} {f g : (x : α) → β x}
    (e : f = g) : ∀ x, f x = g x :=
  fun x => congrArg (fun k => k x) e

theorem logic23obstruction :
    (helperIff% Concise.CrossPole.crossPole_eq_zero_iff._simp_1_1) ↔
    (∀ {α : Sort u_1} {β : α → Sort u_2} {f g : (x : α) → β x},
      (∀ x, f x = g x) → f = g) :=
  by
    constructor
    · intro h α β f g
      exact (@h α β f g).mpr
    intro ext α β f g
    exact ⟨logic23forward,@ext α β f g⟩

theorem logic24 : helperIff% Concise.CrossPole.crossPole_eq_zero_iff._simp_1_2 := by
  intro n P
  constructor
  · exact fun f => ⟨f _,fun i => f _⟩
  rintro ⟨h,t⟩ ⟨i,lt⟩
  cases i with
  | zero => exact h
  | succ i => exact t ⟨i,Nat.lt_of_succ_lt_succ lt⟩

theorem logic25 : helperIff% Concise.CubicCertificate.coefficientCalculations_checked._simp_1_1 := by
  intro α p l
  induction l with
  | nil =>
    exact ⟨fun _ x h => (List.not_mem_nil h).elim,fun _ => rfl⟩
  | cons a l ih =>
    constructor
    · intro h x m
      obtain ⟨ha,hl⟩ := ConstructiveSoundness.and_true (p a) (l.all p) h
      cases m with
      | head => exact ha
      | tail _ mem => exact ih.mp hl x mem
    intro h
    change (p a && l.all p) = true
    rw [h a (.head _),ih.mpr (fun x hx => h x (.tail _ hx))]
    rfl

theorem logic26 : helperIff% Concise.CubicCertificate.coefficientFormulas_meaning._simp_1_5 := by
  intro α b l a
  constructor
  · intro h
    cases h with
    | head => exact .inl rfl
    | tail _ m => exact .inr m
  rintro (rfl|h)
  · exact .head _
  exact .tail _ h

theorem logic27 : helperIff% Concise.CubicCertificate.coefficientFormulas_meaning._simp_1_6 := by
  intro α p q a
  constructor
  · exact fun f => ⟨f _ (.inl rfl),fun x h => f _ (.inr h)⟩
  rintro ⟨v,f⟩ x (rfl|m)
  · exact v
  exact f x m

theorem logic28 : helperIff% Concise.DiagonalPackets.phaseDomain_iff_entries._simp_1_4 := fun {_ _ _} => ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩

theorem logic29 : helperIff% Concise.FrameCompletionExtension.auxiliaryFrame_general_position._simp_1_8 := by
  intro R _ a
  have zero : -(0:R) = 0 := SubtractionMonoid.neg_eq_of_add 0 0 (AddZeroClass.zero_add _)
  exact ⟨fun ne z => ne ((congrArg Neg.neg z).trans zero),
    fun ne z => ne ((InvolutiveNeg.neg_neg a).symm.trans ((congrArg Neg.neg z).trans zero))⟩

theorem logic30 : helperIff% Concise.NativeGeometrySemantics.evalTerm_update_of_not_occurs._simp_1_10 := by
  intro a b
  cases a <;> cases b <;> decide

theorem logic31 : helperIff% Concise.PhaseRecovery.kernel_zero_iff._simp_1_1 := by
  intro R _ _ a b
  refine ⟨NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero,?_⟩
  rintro (h|h)
  · exact (congrArg (fun x => x*b) h).trans (MulZeroClass.zero_mul _)
  exact (congrArg (fun x => a*x) h).trans (MulZeroClass.mul_zero _)

theorem logic32 : helperIff% Concise.ProjectiveArithmetic.Construction.atom.injEq := by
  intro a b
  exact ⟨ProjectiveArithmetic.Construction.atom.inj,congrArg _⟩
theorem logic33 : helperIff% Concise.ProjectiveArithmetic.Construction.join.injEq := by
  intro a b c d
  exact ⟨ProjectiveArithmetic.Construction.join.inj,fun h => congrArg₂ _ h.1 h.2⟩
theorem logic34 : helperIff% Concise.ProjectiveArithmetic.Construction.meet.injEq := by
  intro a b c d
  exact ⟨ProjectiveArithmetic.Construction.meet.inj,fun h => congrArg₂ _ h.1 h.2⟩


theorem vectorForward {α : Type u_1} {n : Nat} [Zero α] {v : Fin n → α} {x : α}
    (eq : Matrix.vecCons x v = 0) : x=0 ∧ v=0 :=
  ⟨congrArg (fun f : Fin n.succ → α => f ⟨0,Nat.succ_pos _⟩) eq,
    congrArg (fun f : Fin n.succ → α => fun i : Fin n => f i.succ) eq⟩

theorem vectorObstruction :
    (helperIff% Concise.ProjectiveArithmetic.add_valid._simp_1_32) ↔
    (∀ {α : Type u_1} {n : Nat} [Zero α], Matrix.vecCons (0:α) (0 : Fin n → α) = 0) := by
  constructor
  · intro h α n inst
    exact h.mpr ⟨rfl,rfl⟩
  intro z α n inst v x
  exact ⟨vectorForward,fun h => (congrArg₂ Matrix.vecCons h.1 h.2).trans z⟩

theorem vectorPointwise {α : Type u_1} {n : Nat} [Zero α] {v : Fin n → α} {x : α} :
    (∀ i, Matrix.vecCons x v i = 0) ↔ x=0 ∧ ∀ j, v j=0 := by
  constructor
  · intro h
    exact ⟨h ⟨0,Nat.succ_pos _⟩,fun j => h j.succ⟩
  rintro ⟨z,k⟩ ⟨i,lt⟩
  cases i with
  | zero => exact z
  | succ i => exact k ⟨i,Nat.lt_of_succ_lt_succ lt⟩

theorem quotientZero {G : Type u_1} [GroupWithZero G] {a b : G} :
    a=0 ∨ b=0 → a/b=0 := by
  intro h
  apply (DivInvMonoid.div_eq_mul_inv _ _).trans
  rcases h with z|z
  · exact (congrArg (fun x => x*b⁻¹) z).trans (MulZeroClass.zero_mul _)
  exact (congrArg (fun x => a*x) ((congrArg Inv.inv z).trans GroupWithZero.inv_zero)).trans
    (MulZeroClass.mul_zero _)

theorem quotientNonzero {G : Type u_1} [GroupWithZero G] {a b : G} :
    a/b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 :=
  ⟨fun h => ⟨fun z => h (quotientZero (.inl z)), fun z => h (quotientZero (.inr z))⟩,
    fun h e => mulNZ h.1 (invNZ h.2) ((DivInvMonoid.div_eq_mul_inv _ _).symm.trans e)⟩

theorem quotientWeak {G : Type u_1} [GroupWithZero G] {a b : G} (h : a/b = 0) :
    ¬¬ (a=0 ∨ b=0) :=
  fun no => quotientNonzero.mpr ⟨fun z => no (.inl z),fun z => no (.inr z)⟩ h

theorem quotientDecided {G : Type u_1} [GroupWithZero G] {a b : G}
    [Decidable (a=0)] [Decidable (b=0)] : a/b = 0 ↔ a=0 ∨ b=0 := by
  refine ⟨?_,quotientZero⟩
  intro h
  by_cases ha : a=0
  · exact .inl ha
  by_cases hb : b=0
  · exact .inr hb
  exact (quotientNonzero.mpr ⟨ha,hb⟩ h).elim


/-- Rewriting a proposition itself is equivalent to one-way substitution
    into every predicate of that proposition. -/
theorem arbitraryContext (P Q : Prop) :
    P = Q ↔ ∀ C : Prop → Prop, C P → C Q :=
  ⟨fun e C h => e ▸ h,fun h => h (fun x => P=x) rfl⟩

/-- The logical interface supports substitution exactly in predicates
    that preserve logical equivalence, including implication and negation. -/
theorem logicalContext (P Q : Prop) :
    (P ↔ Q) ↔ ∀ C : Prop → Prop,
      (∀ A B, (A ↔ B) → (C A ↔ C B)) → (C P ↔ C Q) :=
  ⟨fun h C ok => ok _ _ h,fun h => h (fun x => x) (fun _ _ g => g)⟩

theorem unguardedRewrite :
    (∀ P Q : Prop, (P ↔ Q) → ∀ C : Prop → Prop, C P → C Q) ↔
    (∀ P Q : Prop, (P ↔ Q) → P = Q) :=
  ⟨fun rule P Q h => (arbitraryContext P Q).mpr (rule P Q h),
    fun ext P Q h => (arbitraryContext P Q).mp (ext P Q h)⟩

/-- Proof transport through a conjunction in the antecedent and an
    existential inside a negated conclusion, with no equality of propositions. -/
theorem contextExample {α : Type u_1} {P Q : Prop} (eq : P ↔ Q)
    (A : Prop) (B : α → Prop) :
    ((A ∧ P) → ¬ ∃ x, P ∧ B x) ↔ ((A ∧ Q) → ¬ ∃ x, Q ∧ B x) :=
  ⟨fun f h ⟨x,t,v⟩ => f ⟨h.1,eq.mpr h.2⟩ ⟨x,eq.mpr t,v⟩,
    fun f h ⟨x,t,v⟩ => f ⟨h.1,eq.mp h.2⟩ ⟨x,eq.mp t,v⟩⟩

/-- A decision for just the numerator suffices for the quotient rule when
    the denominator has stable equality with zero. -/
theorem quotientStable {G : Type u_1} [GroupWithZero G] {a b : G}
    [Decidable (a=0)] (stable : (¬¬ b=0) → b=0) :
    a/b=0 ↔ a=0 ∨ b=0 := by
  refine ⟨?_,quotientZero⟩
  intro h
  by_cases ha : a=0
  · exact .inl ha
  exact .inr (stable (fun hb => quotientNonzero.mpr ⟨ha,hb⟩ h))

/-- Any unrestricted division-zero biconditional would force inversion
    to reflect zero even without a decision for equality. -/
theorem inverseReflection
    (law : helperIff% Concise.QuadranceSpread.pointLineSpread_zero_iff._simp_1_1)
    {G : Type u_1} [GroupWithZero G] {b : G} (e : b⁻¹ = 0) : b = 0 := by
  have z : (1:G)/b = 0 := (DivInvMonoid.div_eq_mul_inv _ _).trans
    ((MulOneClass.one_mul _).trans e)
  exact ((@law G _ 1 b).mp z).resolve_left notOneZero

/-- Pointwise reasoning needs no equality of functions. This lemma
    carries the same information as equality for all evaluational tests. -/
theorem pointwiseTransport {α : Sort u_1} {β : α → Sort u_2}
    {f g : (x : α) → β x} :
    (∀ x, f x = g x) ↔ ∀ x (P : β x → Prop), P (f x) → P (g x) :=
  ⟨fun h x P t => h x ▸ t,fun h x => h x (fun y => f x=y) rfl⟩


/- Each requested historical signature is checked independently. The nine
   declarations named pending expose only a proposition. -/
theorem result001 : helperIff% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_1 := @logic01
theorem result002 : helperIff% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_2 := @logic02
theorem result003 : helperIff% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_3 := @logic03
theorem result004 : helperIff% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_4 := @logic04
theorem result005 : helperIff% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_5 := @logic05
theorem result006 : helperIff% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_6 := @logic06
theorem result007 : helperIff% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_7 := @logic07
theorem result008 : helperIff% Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_3 := @logic01
theorem result009 : helperIff% Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_4 := @logic02
theorem result010 : helperIff% Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_5 := @logic03
theorem result011 : helperIff% Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_6 := @logic04
theorem result012 : helperIff% Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_7 := @logic05
theorem result013 : helperIff% Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_8 := @logic06
theorem result014 : helperIff% Concise.ArbitraryHermitianGeometry.projection_quadrance_eq._simp_1_9 := @logic07
theorem result015 : helperIff% Concise.BisectorDescent.focusDomain_rescaling._simp_1_2 := @logic08
theorem result016 : helperIff% Concise.BisectorDescent.focusDomain_rescaling._simp_1_3 := @logic09
theorem result017 : helperIff% Concise.CommutatorSpread.commutator_square_trace._simp_1_2 := @logic01
theorem result018 : helperIff% Concise.CommutatorSpread.commutator_square_trace._simp_1_3 := @logic02
theorem result019 : helperIff% Concise.CommutatorSpread.commutator_square_trace._simp_1_4 := @logic03
theorem result020 : helperIff% Concise.CommutatorSpread.commutator_square_trace._simp_1_5 := @logic04
theorem result021 : helperIff% Concise.CommutatorSpread.commutator_square_trace._simp_1_6 := @logic05
theorem result022 : helperIff% Concise.CommutatorSpread.commutator_square_trace._simp_1_7 := @logic06
theorem result023 : helperIff% Concise.CommutatorSpread.commutator_square_trace._simp_1_8 := @logic07
theorem result024 : helperIff% Concise.CompactAngularDistance.phase_mul._simp_1_2 := @logic01
theorem result025 : helperIff% Concise.CompactAngularDistance.phase_mul._simp_1_3 := @logic02
theorem result026 : helperIff% Concise.CompactAngularDistance.phase_mul._simp_1_4 := @logic03
theorem result027 : helperIff% Concise.CompactAngularDistance.phase_mul._simp_1_5 := @logic04
theorem result028 : helperIff% Concise.CompactAngularDistance.phase_mul._simp_1_6 := @logic05
theorem result029 : helperIff% Concise.CompactAngularDistance.phase_mul._simp_1_7 := @logic06
theorem result030 : helperIff% Concise.CompactAngularDistance.phase_mul._simp_1_8 := @logic07
theorem result031 : helperIff% Concise.CompatibleCertificate.Expr.join.injEq := @logic10
theorem result032 : helperIff% Concise.CompatibleCertificate.Expr.meet.injEq := @logic11
theorem result033 : helperIff% Concise.CompatibleCertificate.Expr.select.injEq := @logic12
theorem result034 : helperIff% Concise.CompatibleCertificate.atomEquality_meaning._simp_1_2 := @logic13
theorem result035 : helperIff% Concise.CompatibleCertificate.equalityFormula_meaning._simp_1_2 := @logic14
theorem result036 : helperIff% Concise.CompatibleLogic.coordinateSubspace_empty._simp_1_2 := @logic15
theorem result037 : helperIff% Concise.ConstructiveScope.closedValue_of_registers_nil._simp_1_1 := @logic16
theorem result038 : helperIff% Concise.ConstructiveScope.derivation._simp_1_1 := @logic16
theorem result039 : helperIff% Concise.ConstructiveScope.formula_mem_legacy._simp_1_10 := @logic17
theorem result040 : helperIff% Concise.ConstructiveScope.formula_mem_legacy._simp_1_7 := @logic18
theorem result041 : helperIff% Concise.ConstructiveScope.substituteA_of_not_mem._simp_1_1 := @logic18
theorem result042 : helperIff% Concise.ConstructiveScope.substituteA_of_not_mem._simp_1_2 := @logic19
theorem result043 : helperIff% Concise.ConstructiveScope.supported_of_check._simp_1_2 := @logic20
theorem result044 : helperIff% Concise.ConstructiveScope.term_mem_legacy._simp_1_10 := @logic18
theorem result045 : helperIff% Concise.ConstructiveScope.term_mem_legacy._simp_1_6 := @logic21
theorem result046 : helperIff% Concise.ConstructiveScope.term_mem_legacy._simp_1_8 := @logic22
def pending047 : Prop := helperIff% Concise.CrossPole.crossPole_eq_zero_iff._simp_1_1
theorem result048 : helperIff% Concise.CrossPole.crossPole_eq_zero_iff._simp_1_2 := @logic24
theorem result049 : helperIff% Concise.CubicCertificate.coefficientCalculations_checked._simp_1_1 := @logic25
theorem result050 : helperIff% Concise.CubicCertificate.coefficientFormulas_meaning._simp_1_5 := @logic26
theorem result051 : helperIff% Concise.CubicCertificate.coefficientFormulas_meaning._simp_1_6 := @logic27
theorem result052 : helperIff% Concise.CubicCertificate.expanded_support._simp_1_1 := @logic25
theorem result053 : helperIff% Concise.CubicCertificate.table_support._simp_1_1 := @logic25
theorem result054 : helperIff% Concise.DiagonalPackets.phaseDomain_iff_entries._simp_1_3 := @logic08
theorem result055 : helperIff% Concise.DiagonalPackets.phaseDomain_iff_entries._simp_1_4 := @logic28
theorem result056 : helperIff% Concise.FrameCompletionExtension.auxiliaryFrame_general_position._simp_1_8 := @logic29
theorem result057 : helperIff% Concise.FrameCompletionExtension.replace_height._simp_1_1 := @logic01
theorem result058 : helperIff% Concise.FrameCompletionExtension.replace_height._simp_1_2 := @logic02
theorem result059 : helperIff% Concise.FrameCompletionExtension.replace_height._simp_1_3 := @logic03
theorem result060 : helperIff% Concise.FrameCompletionExtension.replace_height._simp_1_4 := @logic04
theorem result061 : helperIff% Concise.FrameCompletionExtension.replace_height._simp_1_5 := @logic05
theorem result062 : helperIff% Concise.FrameCompletionExtension.replace_height._simp_1_6 := @logic06
theorem result063 : helperIff% Concise.FrameCompletionExtension.replace_height._simp_1_7 := @logic07
theorem result064 : helperIff% Concise.GenericTraceProjectors.projector_scale._simp_1_1 := @logic01
theorem result065 : helperIff% Concise.GenericTraceProjectors.projector_scale._simp_1_2 := @logic02
theorem result066 : helperIff% Concise.GenericTraceProjectors.projector_scale._simp_1_3 := @logic03
theorem result067 : helperIff% Concise.GenericTraceProjectors.projector_scale._simp_1_4 := @logic04
theorem result068 : helperIff% Concise.GenericTraceProjectors.projector_scale._simp_1_5 := @logic05
theorem result069 : helperIff% Concise.GenericTraceProjectors.projector_scale._simp_1_6 := @logic06
theorem result070 : helperIff% Concise.GenericTraceProjectors.projector_scale._simp_1_7 := @logic07
theorem result071 : helperIff% Concise.NativeFiniteSumSemantics.scope_independent._simp_1_2 := @logic25
theorem result072 : helperIff% Concise.NativeGeometrySemantics.evalTerm_update_of_not_occurs._simp_1_10 := @logic30
theorem result073 : helperIff% Concise.NativeGeometrySemantics.nonzeroPremises_sound._simp_1_1 := @logic22
theorem result074 : helperIff% Concise.NativeGeometrySemantics.normalize_sound._simp_1_30 := @logic01
theorem result075 : helperIff% Concise.NativeGeometrySemantics.normalize_sound._simp_1_31 := @logic02
theorem result076 : helperIff% Concise.NativeGeometrySemantics.normalize_sound._simp_1_32 := @logic03
theorem result077 : helperIff% Concise.NativeGeometrySemantics.normalize_sound._simp_1_33 := @logic04
theorem result078 : helperIff% Concise.NativeGeometrySemantics.normalize_sound._simp_1_34 := @logic05
theorem result079 : helperIff% Concise.NativeGeometrySemantics.normalize_sound._simp_1_35 := @logic06
theorem result080 : helperIff% Concise.NativeGeometrySemantics.normalize_sound._simp_1_36 := @logic07
theorem result081 : helperIff% Concise.PhaseRecovery.kernel_zero_iff._simp_1_1 := @logic31
theorem result082 : helperIff% Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_1 := @logic01
theorem result083 : helperIff% Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_2 := @logic02
theorem result084 : helperIff% Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_3 := @logic03
theorem result085 : helperIff% Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_4 := @logic04
theorem result086 : helperIff% Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_5 := @logic05
theorem result087 : helperIff% Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_6 := @logic06
theorem result088 : helperIff% Concise.ProjectionCoefficientSemantics.discarded_norm_cleared._simp_1_7 := @logic07
theorem result089 : helperIff% Concise.ProjectiveArithmetic.Construction.atom.injEq := @logic32
theorem result090 : helperIff% Concise.ProjectiveArithmetic.Construction.join.injEq := @logic33
theorem result091 : helperIff% Concise.ProjectiveArithmetic.Construction.meet.injEq := @logic34
def pending092 : Prop := helperIff% Concise.ProjectiveArithmetic.add_valid._simp_1_32
def pending093 : Prop := helperIff% Concise.ProjectiveArithmetic.frame_domains._simp_1_5
def pending094 : Prop := helperIff% Concise.ProjectiveArithmetic.mul_valid._simp_1_33
def pending095 : Prop := helperIff% Concise.ProjectiveArithmetic.neg_valid._simp_1_31
def pending096 : Prop := helperIff% Concise.ProjectiveArithmetic.sub_valid._simp_1_33
theorem result097 : helperIff% Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_2 := @logic01
theorem result098 : helperIff% Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_3 := @logic02
theorem result099 : helperIff% Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_4 := @logic03
theorem result100 : helperIff% Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_5 := @logic04
theorem result101 : helperIff% Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_6 := @logic05
theorem result102 : helperIff% Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_7 := @logic06
theorem result103 : helperIff% Concise.ProjectiveReciprocal.division_common_factor_cancel._simp_1_8 := @logic07
def pending104 : Prop := helperIff% Concise.ProjectiveReciprocal.division_valid._simp_1_7
def pending105 : Prop := helperIff% Concise.ProjectiveReciprocal.reciprocal_valid._simp_1_7
theorem result106 : helperIff% Concise.QuadranceSpread.discarded_norm._simp_1_1 := @logic01
theorem result107 : helperIff% Concise.QuadranceSpread.discarded_norm._simp_1_2 := @logic02
theorem result108 : helperIff% Concise.QuadranceSpread.discarded_norm._simp_1_3 := @logic03
theorem result109 : helperIff% Concise.QuadranceSpread.discarded_norm._simp_1_4 := @logic04
theorem result110 : helperIff% Concise.QuadranceSpread.discarded_norm._simp_1_5 := @logic05
theorem result111 : helperIff% Concise.QuadranceSpread.discarded_norm._simp_1_6 := @logic06
theorem result112 : helperIff% Concise.QuadranceSpread.discarded_norm._simp_1_7 := @logic07
theorem result113 : helperIff% Concise.QuadranceSpread.pairEta_projection._simp_1_2 := @logic01
theorem result114 : helperIff% Concise.QuadranceSpread.pairEta_projection._simp_1_3 := @logic02
theorem result115 : helperIff% Concise.QuadranceSpread.pairEta_projection._simp_1_4 := @logic03
theorem result116 : helperIff% Concise.QuadranceSpread.pairEta_projection._simp_1_5 := @logic04
theorem result117 : helperIff% Concise.QuadranceSpread.pairEta_projection._simp_1_6 := @logic05
theorem result118 : helperIff% Concise.QuadranceSpread.pairEta_projection._simp_1_7 := @logic06
theorem result119 : helperIff% Concise.QuadranceSpread.pairEta_projection._simp_1_8 := @logic07
def pending120 : Prop := helperIff% Concise.QuadranceSpread.pointLineSpread_zero_iff._simp_1_1
theorem result121 : helperIff% Concise.QuadranceSpread.projection_and_residual_norm._simp_1_2 := @logic01
theorem result122 : helperIff% Concise.QuadranceSpread.projection_and_residual_norm._simp_1_3 := @logic02
theorem result123 : helperIff% Concise.QuadranceSpread.projection_and_residual_norm._simp_1_4 := @logic03
theorem result124 : helperIff% Concise.QuadranceSpread.projection_and_residual_norm._simp_1_5 := @logic04
theorem result125 : helperIff% Concise.QuadranceSpread.projection_and_residual_norm._simp_1_6 := @logic05
theorem result126 : helperIff% Concise.QuadranceSpread.projection_and_residual_norm._simp_1_7 := @logic06
theorem result127 : helperIff% Concise.QuadranceSpread.projection_and_residual_norm._simp_1_8 := @logic07
theorem result128 : helperIff% Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_2 := @logic01
theorem result129 : helperIff% Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_3 := @logic02
theorem result130 : helperIff% Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_4 := @logic03
theorem result131 : helperIff% Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_5 := @logic04
theorem result132 : helperIff% Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_6 := @logic05
theorem result133 : helperIff% Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_7 := @logic06
theorem result134 : helperIff% Concise.QuadranceSpread.quadrance_eq_one_sub_pairEta._simp_1_8 := @logic07
theorem result135 : helperIff% Concise.QuadranceSpread.quadrance_gram_formula._simp_1_3 := @logic01
theorem result136 : helperIff% Concise.QuadranceSpread.quadrance_gram_formula._simp_1_4 := @logic02
theorem result137 : helperIff% Concise.QuadranceSpread.quadrance_gram_formula._simp_1_5 := @logic03
theorem result138 : helperIff% Concise.QuadranceSpread.quadrance_gram_formula._simp_1_6 := @logic04
theorem result139 : helperIff% Concise.QuadranceSpread.quadrance_gram_formula._simp_1_7 := @logic05
theorem result140 : helperIff% Concise.QuadranceSpread.quadrance_gram_formula._simp_1_8 := @logic06
theorem result141 : helperIff% Concise.QuadranceSpread.quadrance_gram_formula._simp_1_9 := @logic07
theorem result142 : helperIff% Concise.RadialMoment.hyperbolicCurve_affine._simp_1_1 := @logic01
theorem result143 : helperIff% Concise.RadialMoment.hyperbolicCurve_affine._simp_1_2 := @logic02
theorem result144 : helperIff% Concise.RadialMoment.hyperbolicCurve_affine._simp_1_3 := @logic03
theorem result145 : helperIff% Concise.RadialMoment.hyperbolicCurve_affine._simp_1_4 := @logic04
theorem result146 : helperIff% Concise.RadialMoment.hyperbolicCurve_affine._simp_1_5 := @logic05
theorem result147 : helperIff% Concise.RadialMoment.hyperbolicCurve_affine._simp_1_6 := @logic06
theorem result148 : helperIff% Concise.RadialMoment.hyperbolicCurve_affine._simp_1_7 := @logic07
theorem result149 : helperIff% Concise.TraceProjectors.projector_scale._simp_1_1 := @logic01
theorem result150 : helperIff% Concise.TraceProjectors.projector_scale._simp_1_2 := @logic02
theorem result151 : helperIff% Concise.TraceProjectors.projector_scale._simp_1_3 := @logic03
theorem result152 : helperIff% Concise.TraceProjectors.projector_scale._simp_1_4 := @logic04
theorem result153 : helperIff% Concise.TraceProjectors.projector_scale._simp_1_5 := @logic05
theorem result154 : helperIff% Concise.TraceProjectors.projector_scale._simp_1_6 := @logic06
theorem result155 : helperIff% Concise.TraceProjectors.projector_scale._simp_1_7 := @logic07
theorem result156 : helperIff% Concise.TrianglePhase.omega_normSq._simp_1_3 := @logic01
theorem result157 : helperIff% Concise.TrianglePhase.omega_normSq._simp_1_4 := @logic02
theorem result158 : helperIff% Concise.TrianglePhase.omega_normSq._simp_1_5 := @logic03
theorem result159 : helperIff% Concise.TrianglePhase.omega_normSq._simp_1_6 := @logic04
theorem result160 : helperIff% Concise.TrianglePhase.omega_normSq._simp_1_7 := @logic05
theorem result161 : helperIff% Concise.TrianglePhase.omega_normSq._simp_1_8 := @logic06
theorem result162 : helperIff% Concise.TrianglePhase.omega_normSq._simp_1_9 := @logic07

end Concise.HelperLogic
