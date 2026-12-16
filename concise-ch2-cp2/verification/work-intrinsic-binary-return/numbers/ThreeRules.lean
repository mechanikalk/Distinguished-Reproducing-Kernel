namespace Concise.Front
attribute [-instance] Rat.instDenselyNormedField Rat.instNormedField
attribute [local instance 3000] CommRing.toRing Rat.commRing

universe u_1 u_2
/-- Exact historical statements, with original universe binders. -/
def numeralRule : Prop := oldType% Concise.ArbitraryHermitianGeometry.normalized_scaled_star._simp_1_1
def functionRule : Prop := oldType% Concise.CrossPole.crossPole_eq_zero_iff._simp_1_1
def divisionRule : Prop := oldType% Concise.QuadranceSpread.pointLineSpread_zero_iff._simp_1_1

def threeRules : Prop :=
  numeralRule.{0} ∧ functionRule.{0,1} ∧ functionRule.{1,1} ∧ divisionRule.{0}

theorem ruleFalse (h : numeralRule.{0}) {α : Type} {x y : α} (ne : x ≠ y) :
    (x=y) = False := by
  letI : Zero α := ⟨y⟩
  exact @h α inferInstance ⟨x⟩ ⟨ne⟩

theorem ruleNeg (h : numeralRule.{0}) (e : functionRule.{0,1}) (P : Prop) (p : P) :
    (¬P) = False := by
  let a : P → Bool := fun _ => true
  let b : P → Bool := fun _ => false
  have z : (true = false) = False := ruleFalse h (fun t => Bool.noConfusion t)
  have n : a ≠ b := fun t => Bool.noConfusion (congrArg (fun g => g p) t)
  exact (congrArg (fun t : Prop => P → t) z.symm).trans
    ((@e _ _ a b).symm.trans (ruleFalse h n))

theorem ruleExt (h : functionRule.{1,1}) : dependentExt.{0} :=
  fun {_ _ a b} p => Eq.mpr (@h _ _ a b) p

/- Specialize the pinned logical supplement's decision functions
   to ordinary types so that no choice of decision for P is needed. -/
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

def bitMul (a b : ULift.{0} Bool) : ULift.{0} Bool := ⟨a.down && b.down⟩

theorem bit_assoc (a b c : ULift.{0} Bool) :
    bitMul (bitMul a b) c = bitMul a (bitMul b c) := by
  obtain ⟨x⟩ := a
  obtain ⟨y⟩ := b
  obtain ⟨z⟩ := c
  cases x <;> cases y <;> cases z <;> rfl

theorem bit_cancel (P : Prop) (ext : dependentExt.{0})
    (a : Decidable P → ULift.{0} Bool) (nz : a ≠ (fun _ => ⟨false⟩)) :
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
def decisionGroup (P : Prop) (ext : dependentExt.{0}) :
    GroupWithZero (Decidable P → ULift.{0} Bool) where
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

theorem division_weak (q : divisionRule.{0}) (ext : dependentExt.{0}) :
    ∀ P : Prop, ¬P ∨ ¬¬P := by
  intro P
  let a : Decidable P → ULift.{0} Bool := fun d => ⟨@decide P d⟩
  let b : Decidable P → ULift.{0} Bool := fun d => ⟨!(@decide P d)⟩
  have prod : (fun d => bitMul (a d) (b d)) = fun _ => ⟨false⟩ := by
    apply ext
    intro d
    cases d <;> rfl
  rcases Eq.mp (@q _ (decisionGroup P ext) a b) prod with left | right
  · exact .inl fun p => Bool.noConfusion
      (congrArg (fun f : Decidable P → ULift.{0} Bool => (f (.isTrue p)).down) left)
  exact .inr fun np => Bool.noConfusion
    (congrArg (fun f : Decidable P → ULift.{0} Bool => (f (.isFalse np)).down) right)


/-- Triple negations distinguish the two branches even when there
    is no decision of P as data. The output is a literal equality. -/
theorem tripleStable (law : threeRules) {P Q : Prop} (h : P ↔ Q) :
    (¬¬¬P) = (¬¬¬Q) := by
  obtain ⟨n,f,e,d⟩ := law
  rcases division_weak d (ruleExt e) P with p|p
  · have r := ruleNeg n f _ p
    have s := ruleNeg n f (¬Q) (fun q => p (h.mpr q))
    exact congrArg Not (r.trans s.symm)
  · exact (ruleNeg n f _ p).trans
      (ruleNeg n f (¬¬Q) (fun q => p (fun t => q (h.mp t)))).symm

/-- The discriminator uses raw sequences alone. No quotient
    soundness or general propositional extensionality is invoked. -/
theorem ruleSequence (law : threeRules) : rawTest := by
  refine ⟨fun x => ¬¬¬ ((1:Sequences) ≈ x),fun k => k discriminate,
    fun h => h (fun k => k (Setoid.refl _)),?_⟩
  intro a b e
  exact tripleStable law ⟨fun p => Setoid.trans p e,fun p => Setoid.trans p (Setoid.symm e)⟩

theorem eightOfThree (law : threeRules) : residual :=
  (projectionResidual (projectionFull.mpr (ruleExt law.2.2.1))).mpr
    (directComplex.mp (testSeparate (ruleSequence law)))

theorem combinedOfThree (law : threeRules) :
    residual ∧ forgetInverse.{1,1,1} ∧ zeroLeftLaw.{0,0} ∧ zeroRightLaw.{0,0} ∧ scalarOneLaw.{0,0,0} :=
  have ext : dependentExt.{0} := ruleExt law.2.2.1
  ⟨eightOfThree law, projectionFull.mpr ext, sectionLeft.mpr ext, sectionRight.mpr ext, scalarSection.mpr ext⟩

theorem threeEnough :
    threeRules ∧ residual ∧ forgetInverse.{1,1,1} ∧ zeroLeftLaw.{0,0} ∧ zeroRightLaw.{0,0} ∧
      scalarOneLaw.{0,0,0} ↔ threeRules :=
  ⟨And.left, fun h => ⟨h,combinedOfThree h⟩⟩

end Concise.Front
