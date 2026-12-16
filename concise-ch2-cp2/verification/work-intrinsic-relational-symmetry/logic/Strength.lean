namespace EqualitySyntax
open Lean Elab Term

elab "historical% " n:ident : term => do
  let info ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo n)
  return info.type.instantiateLevelParams info.levelParams
    ([Level.param `u, Level.param `v].take info.levelParams.length)
end EqualitySyntax

namespace Concise.LogicalStrength
open HelperLogic
universe u v w

/-- Equality is stable if ruling out inequality provides equality. -/
def stableEq : Prop :=
  ∀ {α : Type u} {x y : α}, (¬¬ x = y) → x = y

def splitEq : Prop :=
  ∀ {α : Type u} (x y : α), x = y ∨ x ≠ y

def weakExcluded : Prop :=
  ∀ P : Prop, ¬P ∨ ¬¬P

def pointwise : Prop :=
  ∀ {α : Sort u} {β : α → Sort v} {f g : (a : α) → β a},
    (∀ a, f a = g a) → f = g

def stableInverse : Prop :=
  ∀ {G : Type u} [GroupWithZero G] {a : G}, a⁻¹ = 0 → a = 0

/- One exact proposition for each distinct interface. -/
def raw01 : Prop := historical% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_1
def raw02 : Prop := historical% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_2
def raw03 : Prop := historical% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_3
def raw04 : Prop := historical% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_4
def raw05 : Prop := historical% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_5
def raw06 : Prop := historical% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_6
def raw07 : Prop := historical% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_7
def raw08 : Prop := historical% Concise.BisectorDescent.focusDomain_rescaling._simp_1_2
def raw09 : Prop := historical% Concise.BisectorDescent.focusDomain_rescaling._simp_1_3
def raw10 : Prop := historical% Concise.CompatibleCertificate.Expr.join.injEq
def raw11 : Prop := historical% Concise.CompatibleCertificate.Expr.meet.injEq
def raw12 : Prop := historical% Concise.CompatibleCertificate.Expr.select.injEq
def raw13 : Prop := historical% Concise.CompatibleCertificate.atomEquality_meaning._simp_1_2
def raw14 : Prop := historical% Concise.CompatibleCertificate.equalityFormula_meaning._simp_1_2
def raw15 : Prop := historical% Concise.CompatibleLogic.coordinateSubspace_empty._simp_1_2
def raw16 : Prop := historical% Concise.ConstructiveScope.closedValue_of_registers_nil._simp_1_1
def raw17 : Prop := historical% Concise.ConstructiveScope.formula_mem_legacy._simp_1_10
def raw18 : Prop := historical% Concise.ConstructiveScope.formula_mem_legacy._simp_1_7
def raw19 : Prop := historical% Concise.ConstructiveScope.substituteA_of_not_mem._simp_1_2
def raw20 : Prop := historical% Concise.ConstructiveScope.supported_of_check._simp_1_2
def raw21 : Prop := historical% Concise.ConstructiveScope.term_mem_legacy._simp_1_6
def raw22 : Prop := historical% Concise.ConstructiveScope.term_mem_legacy._simp_1_8
def raw23 : Prop := historical% Concise.CrossPole.crossPole_eq_zero_iff._simp_1_1
def raw24 : Prop := historical% Concise.CrossPole.crossPole_eq_zero_iff._simp_1_2
def raw25 : Prop := historical% Concise.CubicCertificate.coefficientCalculations_checked._simp_1_1
def raw26 : Prop := historical% Concise.CubicCertificate.coefficientFormulas_meaning._simp_1_5
def raw27 : Prop := historical% Concise.CubicCertificate.coefficientFormulas_meaning._simp_1_6
def raw28 : Prop := historical% Concise.DiagonalPackets.phaseDomain_iff_entries._simp_1_4
def raw29 : Prop := historical% Concise.FrameCompletionExtension.auxiliaryFrame_general_position._simp_1_8
def raw30 : Prop := historical% Concise.NativeGeometrySemantics.evalTerm_update_of_not_occurs._simp_1_10
def raw31 : Prop := historical% Concise.PhaseRecovery.kernel_zero_iff._simp_1_1
def raw32 : Prop := historical% Concise.ProjectiveArithmetic.Construction.atom.injEq
def raw33 : Prop := historical% Concise.ProjectiveArithmetic.Construction.join.injEq
def raw34 : Prop := historical% Concise.ProjectiveArithmetic.Construction.meet.injEq
def raw35 : Prop := historical% Concise.ProjectiveArithmetic.add_valid._simp_1_32
def raw36 : Prop := historical% Concise.QuadranceSpread.pointLineSpread_zero_iff._simp_1_1

/-- One extra point is the identity. The product of any two old points
    is the basepoint. The negative cancellation hypothesis makes this
    into a group with zero whenever all old points are densely equal. -/
def collapseMul {α : Type u} (z : α) : Option α → Option α → Option α
  | none,b => b
  | a,none => a
  | some _,some _ => some z

def collapseInv {α : Type u} (z : α) : Option α → Option α
  | none => none
  | some _ => some z

@[reducible]
def collapseGroup {α : Type u} (z : α) (dense : ∀ x, ¬¬x=z) :
    GroupWithZero (Option α) where
  mul := collapseMul z
  one := none
  zero := some z
  inv := collapseInv z
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  zero_mul := by intro a; cases a <;> rfl
  mul_zero := by intro a; cases a <;> rfl
  inv_zero := rfl
  exists_pair_ne := ⟨none,some z,by intro h; cases h⟩
  mul_inv_cancel := by
    intro a ne
    cases a with
    | none => rfl
    | some x => exact (dense x fun e => ne (congrArg some e)).elim

theorem inverse_exact : stableInverse.{u} ↔ stableEq.{u} := by
  constructor
  · intro rule α x y nn
    let A := {a : α // ¬¬ a=y}
    let z : A := ⟨y,fun no => no rfl⟩
    let a : A := ⟨x,nn⟩
    have dense (t : A) : ¬¬ t=z := by
      intro no
      obtain ⟨v,h⟩ := t
      apply h
      intro e
      subst v
      exact no rfl
    have e : some a = some z := @rule (Option A) (collapseGroup z dense) (some a) rfl
    exact congrArg Subtype.val (Option.some.inj e)
  intro stable G inst a e
  exact stable fun nz => invNZ nz e

theorem division_stable (q : pending120.{u}) : stableEq.{u} :=
  inverse_exact.mp (fun {_} [_] {_} => inverseReflection q)

theorem decision_unique {P : Prop} (d e : Decidable P) : d=e := by
  cases d with
  | isTrue p =>
    cases e with
    | isTrue _ => rfl
    | isFalse np => exact (np p).elim
  | isFalse np =>
    cases e with
    | isFalse _ => rfl
    | isTrue p => exact (np p).elim

def bitMul (a b : ULift.{u} Bool) : ULift.{u} Bool := ⟨a.down && b.down⟩

theorem bit_assoc (a b c : ULift.{u} Bool) :
    bitMul (bitMul a b) c = bitMul a (bitMul b c) := by
  obtain ⟨x⟩ := a
  obtain ⟨y⟩ := b
  obtain ⟨z⟩ := c
  cases x <;> cases y <;> cases z <;> rfl

theorem bit_cancel (P : Prop) (ext : pointwise.{1,u+1})
    (a : Decidable P → ULift.{u} Bool) (nz : a ≠ (fun _ => ⟨false⟩)) :
    (fun d => bitMul (a d) (a d)) = fun _ => ⟨true⟩ := by
  apply ext
  intro d
  cases e : (a d).down with
  | false =>
    apply False.elim
    apply nz
    apply ext
    intro t
    rw [decision_unique t d]
    exact congrArg ULift.up e
  | true => exact congrArg ULift.up (congrArg₂ Bool.and e e)

/-- A decision need not be available. The type of decisions is a
    subsingleton and cannot be empty. Functions on it support a two-point
    multiplication, and every nonzero function must be constantly true. -/
@[reducible]
def decisionGroup (P : Prop) (ext : pointwise.{1,u+1}) :
    GroupWithZero (Decidable P → ULift.{u} Bool) where
  mul := fun a b d => bitMul (a d) (b d)
  one := fun _ => ⟨true⟩
  zero := fun _ => ⟨false⟩
  inv := fun a => a
  mul_assoc := fun a b c => ext (fun d => bit_assoc (a d) (b d) (c d))
  one_mul := by
    intro a
    apply ext
    intro d
    change bitMul ⟨true⟩ (a d) = a d
    obtain ⟨k⟩ := a d
    cases k <;> rfl
  mul_one := by
    intro a
    apply ext
    intro d
    change bitMul (a d) ⟨true⟩ = a d
    obtain ⟨k⟩ := a d
    cases k <;> rfl
  zero_mul := by
    intro a
    apply ext
    intro d
    change bitMul ⟨false⟩ (a d) = ⟨false⟩
    obtain ⟨k⟩ := a d
    cases k <;> rfl
  mul_zero := by
    intro a
    apply ext
    intro d
    change bitMul (a d) ⟨false⟩ = ⟨false⟩
    obtain ⟨k⟩ := a d
    cases k <;> rfl
  inv_zero := rfl
  exists_pair_ne := by
    refine ⟨fun _ => ⟨true⟩,fun _ => ⟨false⟩,?_⟩
    intro e
    have no (d : Decidable P) : False :=
      Bool.noConfusion (congrArg (fun f => (f d).down) e)
    exact no (.isFalse fun p => no (.isTrue p))
  mul_inv_cancel := bit_cancel P ext

theorem division_weak (q : pending120.{u}) (ext : pointwise.{1,u+1}) :
    weakExcluded := by
  intro P
  let a : Decidable P → ULift.{u} Bool := fun d => ⟨@decide P d⟩
  let b : Decidable P → ULift.{u} Bool := fun d => ⟨!(@decide P d)⟩
  have prod : (fun d => bitMul (a d) (b d)) = fun _ => ⟨false⟩ := by
    apply ext
    intro d
    cases d <;> rfl
  rcases (@q _ (decisionGroup P ext) a b).mp prod with left | right
  · exact .inl fun p => Bool.noConfusion
      (congrArg (fun f : Decidable P → ULift.{u} Bool => (f (.isTrue p)).down) left)
  exact .inr fun np => Bool.noConfusion
    (congrArg (fun f : Decidable P → ULift.{u} Bool => (f (.isFalse np)).down) right)

theorem split_of_stable (s : stableEq.{u}) (weak : weakExcluded) :
    splitEq.{u} :=
  fun {_} x y => (weak (x=y)).elim Or.inr fun nn => .inl (s nn)

theorem division_of_split (d : splitEq.{u}) : pending120.{u} := by
  intro G group a b
  refine ⟨?_,quotientZero⟩
  intro e
  rcases d a 0 with ha|ha
  · exact .inl ha
  rcases d b 0 with hb|hb
  · exact .inr hb
  exact (quotientNonzero.mpr ⟨ha,hb⟩ e).elim

theorem division_exact (ext : pointwise.{1,u+1}) :
    pending120.{u} ↔ splitEq.{u} :=
  ⟨fun q => split_of_stable (division_stable q) (division_weak q ext),division_of_split⟩

theorem division_alternate (ext : pointwise.{1,u+1}) :
    pending120.{u} ↔ stableEq.{u} ∧ weakExcluded :=
  ⟨fun q => ⟨division_stable q,division_weak q ext⟩,
    fun h => division_of_split (split_of_stable h.1 h.2)⟩

/-- Even the inverse-only consequence forces double negation elimination
    when equality of inhabited propositions with True is available. -/
theorem division_excluded (q : pending120.{0}) (truth : ∀ P : Prop, P → P = True) :
    ∀ P : Prop, P ∨ ¬P := by
  intro P
  have e : (P ∨ ¬P) = True := division_stable q fun deny =>
    deny (truth _ (.inr (fun p => deny (truth _ (.inl p)))))
  exact Eq.mpr e True.intro

theorem division_excluded_iff (ext : ∀ P Q : Prop, (P ↔ Q) → P = Q) :
    pending120.{0} ↔ ∀ P : Prop, P ∨ ¬P :=
  ⟨fun q => division_excluded q fun P p => ext P True ⟨fun _ => True.intro,fun _ => p⟩,
    fun em => division_of_split (fun {_} x y => em (x=y))⟩

theorem vectors_of_pointwise (ext : pointwise.{1,u+1}) : pending092.{u} := by
  apply vectorObstruction.mpr
  intro α n z
  apply ext
  exact vectorPointwise.mpr ⟨rfl,fun _ => rfl⟩

/-- All nine pending statements at the function universe needed by
    the seven vector tests and the division test. -/
def nine : Prop :=
  pending047.{1,u+1} ∧ pending092.{u} ∧ pending093.{u} ∧ pending094.{u} ∧
    pending095.{u} ∧ pending096.{u} ∧ pending104.{u} ∧ pending105.{u} ∧ pending120.{u}

theorem nine_exact :
    nine.{u} ↔ pointwise.{1,u+1} ∧ splitEq.{u} := by
  constructor
  · rintro ⟨f,_,_,_,_,_,_,_,q⟩
    have e : pointwise.{1,u+1} := logic23obstruction.mp f
    exact ⟨e,(division_exact e).mp q⟩
  rintro ⟨f,d⟩
  have v : pending092.{u} := vectors_of_pointwise f
  exact ⟨logic23obstruction.mpr f,v,v,v,v,v,v,v,division_of_split d⟩

theorem nine_alternate :
    nine.{u} ↔ pointwise.{1,u+1} ∧ stableEq.{u} ∧ weakExcluded := by
  apply Iff.trans nine_exact
  constructor
  · rintro ⟨f,d⟩
    exact ⟨f,(division_alternate f).mp (division_of_split d)⟩
  rintro ⟨f,s,w⟩
  exact ⟨f,split_of_stable s w⟩

/-- Every distinct pair of elements has an equation equal to False. -/
def negativeEquality : Prop :=
  ∀ {α : Type u} {x y : α}, x ≠ y → (x=y) = False

theorem two_exact : raw01.{u} ↔ negativeEquality.{u} := by
  constructor
  · intro h α x y ne
    letI : Zero α := ⟨y⟩
    exact @h α inferInstance ⟨x⟩ ⟨ne⟩
  intro h α z t ne
  exact h (NeZero.ne _)

theorem three_exact : raw02.{u} ↔ negativeEquality.{u} := by
  constructor
  · intro h α x y ne
    letI : Zero α := ⟨y⟩
    exact @h α inferInstance ⟨x⟩ ⟨ne⟩
  intro h α z t ne
  exact h (NeZero.ne _)

theorem four_exact : raw03.{u} ↔ negativeEquality.{u} := by
  constructor
  · intro h α x y ne
    letI : Zero α := ⟨y⟩
    exact @h α inferInstance ⟨x⟩ ⟨ne⟩
  intro h α z t ne
  exact h (NeZero.ne _)

/-- Left projection is a valid multiplication for this particular rule.
    No unit or ring operations occur among its hypotheses. -/
theorem product_exact : raw04.{u} ↔ negativeEquality.{u} := by
  constructor
  · intro h α x y ne
    letI : Mul α := ⟨fun a _ => a⟩
    letI : Zero α := ⟨y⟩
    exact @h α inferInstance inferInstance ⟨fun {_ _} e => .inl e⟩ x x ne ne
  intro h M m z nz a b ha hb
  exact h (fun e => (@logic04 M m z nz a b ha hb).mp e)

def numeric : Prop :=
  raw01.{u} ∧ raw02.{u} ∧ raw03.{u} ∧ raw04.{u} ∧ raw05.{u} ∧ raw06.{u} ∧ raw07.{u}

theorem numeric_exact : numeric.{u} ↔ negativeEquality.{u} := by
  constructor
  · exact fun h => two_exact.mp h.1
  intro h
  refine ⟨two_exact.mpr h,three_exact.mpr h,four_exact.mpr h,product_exact.mpr h,?_,?_,?_⟩
  · intro M m a r n ha
    exact h (fun e => (@logic05 M m a r n ha).mp e)
  · intro G g a n ha
    exact h (fun e => (@logic06 G g a n ha).mp e)
  intro R r c n
  exact h (fun e => (@logic07 R r c n).mp e)

theorem product_negation (zero : raw31.{u}) (demorgan : raw19) : raw08.{u} := by
  intro M m n a b
  exact (congrArg Not (@zero M m n a b)).trans (@demorgan _ _)

theorem function_logical (h : raw23.{u,v}) : pending047.{u,v} := by
  intro α β f g
  exact ⟨Eq.mp (@h α β f g),Eq.mpr (@h α β f g)⟩

theorem vector_equality (functions : raw23.{1,u+1}) (split : raw24) : raw35.{u} := by
  intro α n inst v x
  apply Eq.trans (@functions _ _ (Matrix.vecCons x v) 0)
  apply Eq.trans (@split n _)
  exact congrArg (And (x=0)) (@functions (Fin n) (fun _ => α) v 0).symm

theorem division_logical (h : raw36.{u}) : pending120.{u} := by
  intro G g a b
  exact ⟨Eq.mp (@h G g a b),Eq.mpr (@h G g a b)⟩

theorem exact_forces_split (functions : raw23.{1,u+1}) (division : raw36.{u}) :
    splitEq.{u} :=
  (division_exact (logic23obstruction.mp (function_logical functions))).mp (division_logical division)

theorem shared_right (d : splitEq.{u}) (f : negativeEquality.{u}) {α : Type u} {x y z : α}
    (h : x≠z ↔ y≠z) : (x≠z) = (y≠z) := by
  rcases d x z with ex|nx
  · rcases d y z with ey|ny
    · exact congrArg (fun a => a≠z) (ex.trans ey.symm)
    exact (h.mpr ny ex).elim
  exact congrArg Not ((f nx).trans (f (h.mp nx)).symm)

theorem star_rule (d : splitEq.{u}) (f : negativeEquality.{u}) : raw09.{u} := by
  intro R r s x
  exact shared_right d f (@logic09 R r s x)

theorem neg_rule (d : splitEq.{u}) (f : negativeEquality.{u}) : raw29.{u} := by
  intro R r x
  exact shared_right d f (@logic29 R r x)

theorem cons_rule (append : raw18.{u}) (single : raw22.{u}) : raw26.{u} := by
  intro α b l a
  exact (@append α a [b] l).trans (congrArg (fun p => p ∨ a ∈ l) (@single α a b))

theorem neg_false (f : negativeEquality.{0}) (e : raw23.{0,1}) (P : Prop) (p : P) :
    (¬P) = False := by
  let a : P → Bool := fun _ => true
  let b : P → Bool := fun _ => false
  have z : (true = false) = False := f (fun h => Bool.noConfusion h)
  have n : a ≠ b := fun h => Bool.noConfusion (congrArg (fun g => g p) h)
  exact (congrArg (fun t : Prop => P → t) z.symm).trans
    ((@e _ _ a b).symm.trans (f n))

open CompatibleCertificate
theorem boolean_zero (f : negativeEquality.{0}) (pol : raw13) : (false = false) = (¬False) :=
  (pol (.select (fun _ => false)) 0 false (fun _ => 0)).symm.trans
    (congrArg Not (f (show (0:Nat) ≠ 1 from fun e => Nat.noConfusion e)))

theorem boolean_or (pol : raw13) : raw30 := by
  intro a b
  let u := Expr.select (fun _ => a)
  let v := Expr.select (fun _ => b)
  let ρ := fun _ : Nat => (0:Nat)
  exact (pol (.join u v) 0 false ρ).symm.trans
    (congrArg₂ And (pol u 0 false ρ) (pol v 0 false ρ))

theorem mem_refutation (f : negativeEquality.{0}) (e : raw23.{0,1})
    (pol : raw13) (empty : raw21.{0}) (cons : raw26.{0}) (app : raw18.{0})
    (single : raw22.{0}) : raw20 := by
  intro i xs
  cases v : ConstructiveScope.member i xs with
  | true =>
    exact (f (show true ≠ false from fun h => Bool.noConfusion h)).trans
      (neg_false f e _ ((ConstructiveScope.member_iff _ _).mp v)).symm
  | false =>
    have mfalse : (i ∈ xs) = False := by
      have no := (ConstructiveScope.not_member_iff _ _).mp v
      clear v
      induction xs with
      | nil => exact @empty Nat i
      | cons j xs ih =>
        have ij : i ≠ j := fun q => no (q ▸ .head _)
        have ix : i ∉ xs := fun m => no (.tail _ m)
        have orfalse : (False ∨ False) = False :=
          (congrArg₂ Or (@empty Nat i).symm (@empty Nat i).symm).trans
            ((@app Nat i [] []).symm.trans (@empty Nat i))
        exact (@cons Nat j xs i).trans ((congrArg₂ Or (f ij) (ih ix)).trans orfalse)
    exact (boolean_zero f pol).trans (congrArg Not mfalse.symm)

theorem boolean_one (f : negativeEquality.{0}) (nonempty : raw15.{1})
    (all : raw25.{0}) (empty : raw21.{0}) : (true = true) = (¬False) := by
  have e : (fun i : Unit => i ∈ ([] : List Unit) → false = true) =
      (fun _ : Unit => ¬False) := by
    have t := congrArg₂ (fun p q : Prop => p → q)
      (@empty Unit ()) (f (show false ≠ true from fun h => Bool.noConfusion h))
    exact congrArg (fun p : Prop => fun _ : Unit => p) t
  exact (@all Unit (fun _ => false) []).trans
    ((congrArg (fun p : Unit → Prop => ∀ i, p i) e).trans (@nonempty _ Unit inferInstance))

theorem boolean_and (pol : raw13) (a b : Bool) :
    ((a=true) ∧ (b=true)) = ((a && b) = true) := by
  let u := Expr.select (fun _ => a)
  let v := Expr.select (fun _ => b)
  let ρ := fun _ : Nat => (0:Nat)
  exact (congrArg₂ And (pol u 0 true ρ).symm (pol v 0 true ρ).symm).trans
    (pol (.meet u v) 0 true ρ)

theorem boolean_disj (pol : raw13) (a b : Bool) :
    ((a=true) ∨ (b=true)) = ((a || b) = true) := by
  let u := Expr.select (fun _ => a)
  let v := Expr.select (fun _ => b)
  let ρ := fun _ : Nat => (0:Nat)
  exact (congrArg₂ Or (pol u 0 true ρ).symm (pol v 0 true ρ).symm).trans
    (pol (.join u v) 0 true ρ)

theorem atom_rule (f : negativeEquality.{0}) (pol : raw13) (nonempty : raw15.{1})
    (all : raw25.{0}) (empty : raw21.{0}) : raw14 := by
  have tt := (boolean_zero f pol).trans (boolean_one f nonempty all empty).symm
  have ff : (true=false) = (false=true) :=
    (f (show true ≠ false from fun h => Bool.noConfusion h)).trans
      (f (show false ≠ true from fun h => Bool.noConfusion h)).symm
  have neg (x : Bool) : (x=false) = ((!x)=true) := by
    cases x with
    | true => exact ff
    | false => exact tt
  have test (a b : Bool) : (((a && b) || ((!a) && (!b))) = true) = (a=b) := by
    cases a <;> cases b
    · exact tt.symm
    · rfl
    · exact ff.symm
    rfl
  intro a b i ρ
  have pos := (congrArg₂ And (pol a i true ρ) (pol b i true ρ)).trans
    (boolean_and pol _ _)
  have negs := (congrArg₂ And ((pol a i false ρ).trans (neg _)) ((pol b i false ρ).trans (neg _))).trans
    (boolean_and pol _ _)
  exact (congrArg₂ Or pos negs).trans ((boolean_disj pol _ _).trans (test _ _))

/-- The original division equality has an exact cost once the matching
    zero-product and negative-equation statements are available. -/
theorem division_relative (fn : raw23.{1,u+1}) (negative : raw01.{u})
    (product : raw31.{u}) : raw36.{u} ↔ splitEq.{u} := by
  refine ⟨exact_forces_split fn,?_⟩
  intro d G g a b
  have neg : negativeEquality.{u} := two_exact.mp negative
  have nz : NoZeroDivisors G := by
    constructor
    intro x y e
    rcases d x 0 with hx|hx
    · exact .inl hx
    rcases d y 0 with hy|hy
    · exact .inr hy
    exact (mulNZ hx hy e).elim
  have eq : (b⁻¹ = 0) = (b=0) := by
    rcases d b 0 with hb|hb
    · subst b
      exact congrArg (fun x : G => x=0) GroupWithZero.inv_zero
    exact (neg (invNZ hb)).trans (neg hb).symm
  exact (congrArg (fun x : G => x=0) (DivInvMonoid.div_eq_mul_inv a b)).trans
    ((@product G _ nz a b⁻¹).trans (congrArg (Or (a=0)) eq))

/-- Instances of retained polymorphic statements at the particular
    levels used by Boolean tests, vectors and the division rule. -/
def instances : Prop :=
  raw01.{0} ∧ raw15.{1} ∧ raw18.{0} ∧ raw21.{0} ∧ raw22.{0} ∧
  raw23.{0,1} ∧ raw23.{1,u+1} ∧ raw25.{0}

def historical : Prop :=
  instances.{u} ∧
  raw01.{u} ∧ raw02.{u} ∧ raw03.{u} ∧ raw04.{u} ∧ raw05.{u} ∧
  raw06.{u} ∧ raw07.{u} ∧ raw08.{u} ∧ raw09.{u} ∧ raw10 ∧
  raw11 ∧ raw12 ∧ raw13 ∧ raw14 ∧ raw15.{u} ∧
  raw16.{u} ∧ raw17 ∧ raw18.{u} ∧ raw19 ∧ raw20 ∧
  raw21.{u} ∧ raw22.{u} ∧ raw23.{v,w} ∧ raw24 ∧ raw25.{u} ∧
  raw26.{u} ∧ raw27.{u} ∧ raw28 ∧ raw29.{u} ∧ raw30 ∧
  raw31.{u} ∧ raw32 ∧ raw33 ∧ raw34 ∧ raw35.{u} ∧
  raw36.{u}

def reduced : Prop :=
  instances.{u} ∧
  raw01.{u} ∧ raw10 ∧ raw11 ∧ raw12 ∧ raw13 ∧
  raw15.{u} ∧ raw16.{u} ∧ raw17 ∧ raw18.{u} ∧ raw19 ∧
  raw21.{u} ∧ raw22.{u} ∧ raw23.{v,w} ∧ raw24 ∧ raw25.{u} ∧
  raw27.{u} ∧ raw28 ∧ raw31.{u} ∧ raw32 ∧ raw33 ∧
  raw34 ∧ raw36.{u}

/-- Each conjunct keeps its original statement. Every removed interface
    is proved from other members of the same collection. -/
theorem compression : historical.{u,v,w} ↔ reduced.{u,v,w} := by
  constructor
  · rintro ⟨l,h01,_,_,_,_,
        _,_,_,_,h10,
        h11,h12,h13,_,h15,
        h16,h17,h18,h19,_,
        h21,h22,h23,h24,h25,
        _,h27,h28,_,_,
        h31,h32,h33,h34,_,
        h36⟩
    exact ⟨l,h01,h10,h11,h12,h13,
        h15,h16,h17,h18,h19,
        h21,h22,h23,h24,h25,
        h27,h28,h31,h32,h33,
        h34,h36⟩
  rintro ⟨l,h01,h10,h11,h12,h13,
        h15,h16,h17,h18,h19,
        h21,h22,h23,h24,h25,
        h27,h28,h31,h32,h33,
        h34,h36⟩
  have neg : negativeEquality.{u} := two_exact.mp h01
  obtain ⟨_,_,_,_,n5,n6,n7⟩ := numeric_exact.mpr neg
  obtain ⟨k,nh,append,empty,single,fn,vec,all⟩ := l
  have d : splitEq.{u} := exact_forces_split vec h36
  have small : negativeEquality.{0} := two_exact.mp k
  exact ⟨⟨k,nh,append,empty,single,fn,vec,all⟩,
    h01,
    three_exact.mpr neg,
    four_exact.mpr neg,
    product_exact.mpr neg,
    n5,
    n6,
    n7,
    product_negation h31 h19,
    star_rule d neg,
    h10,
    h11,
    h12,
    h13,
    atom_rule small h13 nh all empty,
    h15,
    h16,
    h17,
    h18,
    h19,
    mem_refutation small fn h13 empty (cons_rule append single) append single,
    h21,
    h22,
    h23,
    h24,
    h25,
    cons_rule h18 h22,
    h27,
    h28,
    neg_rule d neg,
    boolean_or h13,
    h31,
    h32,
    h33,
    h34,
    vector_equality vec h24,
    h36⟩

theorem compression_lower (h : reduced.{u,v,w}) :
    splitEq.{u} ∧ pointwise.{v,w} ∧ weakExcluded ∧ negativeEquality.{u} := by
  obtain ⟨l,h01,_,_,_,_,_,_,_,_,_,_,_,h23,_,_,_,_,_,_,_,_,h36⟩ := h
  obtain ⟨_,_,_,_,_,_,vec,_⟩ := l
  exact ⟨exact_forces_split vec h36,logic23obstruction.mp (function_logical h23),
    division_weak (division_logical h36) (logic23obstruction.mp (function_logical vec)),
    two_exact.mp h01⟩

theorem lower_domain (e : pointwise.{1,u+1}) : pointwise.{0,1} := by
  intro α β f g eq
  have h : (fun i : PLift α => ULift.up.{u} (f i.down)) =
      (fun i : PLift α => ULift.up.{u} (g i.down)) :=
    e fun i => congrArg ULift.up (eq i.down)
  exact congrArg (fun k : (i : PLift α) → ULift.{u} (β i.down) => fun x => (k ⟨x⟩).down) h

theorem lower_split (d : splitEq.{u}) : splitEq.{0} := by
  intro α x y
  rcases d (ULift.up.{u} x) (ULift.up.{u} y) with eq|ne
  · exact .inl (congrArg ULift.down eq)
  exact .inr fun t => ne (congrArg ULift.up t)

def propEquality : Prop := ∀ P Q : Prop, (P ↔ Q) → P = Q

theorem raw_function (pe : propEquality) (fe : pointwise.{u,v}) : raw23.{u,v} := by
  intro α β f g
  exact pe _ _ ⟨logic23forward,fe⟩

theorem raw_numeral (pe : propEquality) : raw01.{u} := by
  intro α o n d
  exact pe _ _ (@logic01 α o n d)

theorem raw_nonempty (pe : propEquality) : raw15.{u} := by
  intro b α i
  exact pe _ _ (@logic15 b α i)

theorem raw_append (pe : propEquality) : raw18.{u} := by
  intro α a s t
  exact pe _ _ (@logic18 α a s t)

theorem raw_nil (pe : propEquality) : raw21.{u} := by
  intro α a
  exact pe _ _ (@logic21 α a)

theorem raw_single (pe : propEquality) : raw22.{u} := by
  intro α a b
  exact pe _ _ (@logic22 α a b)

theorem raw_all (pe : propEquality) : raw25.{u} := by
  intro α p l
  exact pe _ _ (@logic25 α p l)

/-- This theorem isolates the cost of adding proposition equality. Its
    premise is quantified. It never calls Lean's extension rule. -/
theorem historical_relative (pe : propEquality) :
    historical.{u,v,w} ↔ pointwise.{v,w} ∧ pointwise.{1,u+1} ∧
      (∀ P : Prop, P ∨ ¬P) := by
  apply Iff.trans compression
  constructor
  · intro h
    obtain ⟨d,funext',_,_⟩ := compression_lower h
    obtain ⟨_,_,_,_,_,_,vec,_⟩ := h.1
    refine ⟨funext',logic23obstruction.mp (function_logical vec),?_⟩
    intro P
    rcases lower_split d P True with yes|no
    · exact .inl (Eq.mpr yes True.intro)
    exact .inr (fun p => no (pe _ _ ⟨fun _ => True.intro,fun _ => p⟩))
  rintro ⟨fe,vec,em⟩
  have tests : instances.{u} :=
    ⟨raw_numeral pe,raw_nonempty pe,raw_append pe,raw_nil pe,raw_single pe,
      raw_function pe (lower_domain vec),raw_function pe vec,raw_all pe⟩
  refine ⟨tests,raw_numeral pe,?_,?_,?_,?_,raw_nonempty pe,?_,?_,raw_append pe,?_,
    raw_nil pe,raw_single pe,raw_function pe fe,?_,raw_all pe,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun a b c d => pe _ _ (logic10 a b c d)
  · exact fun a b c d => pe _ _ (logic11 a b c d)
  · exact fun a b => pe _ _ (logic12 a b)
  · exact fun a i b ρ => pe _ _ (logic13 a i b ρ)
  · intro α p q
    exact pe _ _ (@logic16 α p q)
  · exact fun i j xs => pe _ _ (logic17 i j xs)
  · intro p q
    exact pe _ _ (@logic19 p q)
  · intro n P
    exact pe _ _ (@logic24 n P)
  · intro α p q a
    exact pe _ _ (@logic27 α p q a)
  · intro a b c
    exact pe _ _ (@logic28 a b c)
  · intro M m n a b
    exact pe _ _ (@logic31 M m n a b)
  · exact fun a b => pe _ _ (logic32 a b)
  · exact fun a b c d => pe _ _ (logic33 a b c d)
  · exact fun a b c d => pe _ _ (logic34 a b c d)
  intro G g a b
  have div : pending120.{u} := division_of_split (fun {_} x y => em (x=y))
  exact pe _ _ (@div G g a b)

end Concise.LogicalStrength
