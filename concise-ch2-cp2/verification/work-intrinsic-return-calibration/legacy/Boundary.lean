universe w

/-- A nonidentity involution has a moved input. The involution law
    itself is stated pointwise. -/
def detects : Prop :=
  ∀ {A : Type u} (r : A → A), (∀ a, r (r a) = a) →
    r ≠ (fun a => a) → ∃ a, r a ≠ a

/-- The exchange of two bits over the lift of P suffices. -/
theorem detectDNE (h : detects.{u}) : eliminate := by
  intro P nn
  let A := ULift.{u} (PLift P × Bool)
  let turn : A → A := fun a => ⟨(a.down.1,!a.down.2)⟩
  have twice : ∀ a, turn (turn a) = a := by
    rintro ⟨q,b⟩
    cases b <;> rfl
  have diff : turn ≠ (fun a => a) := by
    intro eq
    exact nn (fun p => Bool.noConfusion
      (congrArg (fun f : A → A => (f ⟨⟨p⟩,false⟩).down.2) eq))
  obtain ⟨a,_⟩ := h turn twice diff
  exact a.down.1.down

theorem detectMaps (h : detects.{u}) : dependentExt.{u} := by
  have fixed {A : Type u} (r : A → A) (q : ∀ x, r x=x) : r = (fun x => x) := by
    apply detectDNE h
    intro no
    obtain ⟨x,m⟩ := h r (fun a => (q _).trans (q a)) no
    exact m (q x)
  apply graphExt
  intro A B f g k left _ _ right
  have l := fixed (fun x => g (f x)) left
  have r := fixed (fun x => f (k x)) right
  exact (congrArg (fun a : B → B => fun x => g (a x)) r).symm.trans
    (congrArg (fun a : A → A => fun x => a (k x)) l)

theorem detectExact : detects.{u} ↔ eliminate ∧ dependentExt.{u} := by
  refine ⟨fun h => ⟨detectDNE h,detectMaps h⟩,?_⟩
  rintro ⟨d,e⟩ A r _ no
  exact d _ (fun none => no (e (fun a => d _ (fun diff => none ⟨a,diff⟩))))

/-- The map test descends even to a proof domain or a proof codomain. -/
theorem sortMaps (e : dependentExt.{max u v w})
    {A : Sort v} {B : A → Sort w} {f g : ∀ a, B a} (p : ∀ a, f a=g a) : f=g := by
  let T := ULift.{max u v w} (PLift A)
  let U (a : T) := ULift.{max u v w} (PLift (B a.down.down))
  let lift (k : ∀ a, B a) (a : T) : U a := ⟨⟨k a.down.down⟩⟩
  have eq : lift f = lift g :=
    e (fun a => congrArg (fun b : B a.down.down => (⟨⟨b⟩⟩ : U a)) (p _))
  exact congrArg (fun r : ∀ a, U a => fun x : A => (r ⟨⟨x⟩⟩).down.down) eq

theorem lowerSmall (e : dependentExt.{u}) : dependentExt.{0} := by
  intro A B f g p
  let T := ULift.{u} A
  let U (a : T) := ULift.{u} (B a.down)
  let lift (k : ∀ a, B a) (a : T) : U a := ⟨k a.down⟩
  have eq : lift f = lift g :=
    e (fun a => congrArg (fun b : B a.down => (⟨b⟩ : U a)) (p _))
  exact congrArg (fun r : ∀ a, U a => fun x : A => (r ⟨x⟩).down) eq

theorem mixedFunction (pe : identify) (e : dependentExt.{max u v}) :
    t047.{1,u+1} := by
  intro A B f g
  refine pe ⟨fun h x => congrFun h x,?_⟩
  intro p
  let T := ULift.{max u v} A
  let U (a : T) := ULift.{v} (B a.down)
  let lift (k : ∀ a, B a) (a : T) : U a := ⟨k a.down⟩
  have eq : lift f = lift g :=
    e (fun a => congrArg (fun b : B a.down => (⟨b⟩ : U a)) (p _))
  exact congrArg (fun r : ∀ a, U a => fun x : A => (r ⟨x⟩).down) eq

theorem finiteByEquality (pe : identify) : r1 := by
  intro n P
  apply pe
  constructor
  · exact fun h => ⟨h 0,fun i => h i.succ⟩
  rintro ⟨h,t⟩ i
  cases i using Fin.cases with
  | zero => exact h
  | succ j => exact t j

def archive : Prop :=
  (filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual) ∧ nine.{0}

theorem archiveUnder (pe : identify) : archive ↔ detects.{0} := by
  constructor
  · exact fun h => detectExact.mpr (lower h.1)
  intro h
  have core := (exactUnder pe).mp (detectExact.mp h)
  obtain ⟨z,_,_,_,u,_,d⟩ := sixOf core
  exact ⟨core,(nineExact z u d).mpr (finiteByEquality pe)⟩

/-- The 119 arithmetic probes and the remaining 34 in the filter,
    allowing an arbitrary sort domain and an independent codomain.
    The repair family is also retained at its original level u. -/
def schemes : Prop :=
  t047.{v,w} ∧ arithmetic.{u} ∧ nine.{u} ∧ t015.{u} ∧ t016.{u} ∧
  t031 ∧ t032 ∧ t033 ∧ t034 ∧ t035 ∧ t036.{v} ∧ t037.{u} ∧ t038.{u} ∧
  t039 ∧ t040.{u} ∧ t041.{u} ∧ t042 ∧ t043 ∧ t044.{u} ∧ t045.{u} ∧ t046.{u} ∧
  t048.{u} ∧ t049.{u} ∧ t050.{v} ∧ t051.{u} ∧ t052.{u} ∧ t053.{u} ∧ t054 ∧
  t069.{u} ∧ t070 ∧ t071.{u} ∧ t079.{u} ∧ t087 ∧ t088 ∧ t089 ∧ t111.{u}

theorem schemeList (pe : identify) : t048.{u} := by
  intro A p l
  induction l with
  | nil => exact pe ⟨fun _ _ h => (nomatch h),fun _ => rfl⟩
  | cons a l ih =>
    refine (boolean pe (p a) (l.all p)).1.trans ?_
    apply pe
    constructor
    · rintro ⟨u,v⟩ b h
      cases h with
      | head => exact u
      | tail _ t => exact Eq.mp ih v b t
    · exact fun h => ⟨h _ (.head _),Eq.mpr ih (fun b m => h b (.tail _ m))⟩

theorem schemeDivision (pe : identify) (d : eliminate) : t111.{u} := by
  intro G inst a b
  apply pe
  constructor
  · intro eq
    cases splitTruth d (a=0) with
    | inl hit => exact .inl hit
    | inr no =>
      exact .inr (d _ (fun bad => mulNZ no (invNZ bad)
        ((DivInvMonoid.div_eq_mul_inv a b).symm.trans eq)))
  rintro (rfl|rfl)
  · exact (DivInvMonoid.div_eq_mul_inv _ _).trans (MulZeroClass.zero_mul _)
  exact (DivInvMonoid.div_eq_mul_inv _ _).trans
    ((congrArg (fun y : G => a*y) GroupWithZero.inv_zero).trans (MulZeroClass.mul_zero _))

theorem schemeUpper (pe : identify) (h : archive) (fn : t047.{v,w}) (fx : t047.{1,u+1}) :
    schemes.{u,v,w} := by
  obtain ⟨_,a,b,c,p,q,_,_,i,_,neg,bit,_,_,_,_,_,assoc,s,_,x,y,g,_⟩ := joint.mpr h.1
  have d := (lower h.1).1
  have z : t001.{u} := by
    intro A _ _ _
    exact pe ⟨NeZero.ne _,False.elim⟩
  have m : t079.{u} := by
    intro A inst nz l r
    refine pe ⟨fun e => NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero e,?_⟩
    rintro (rfl|rfl)
    · exact MulZeroClass.zero_mul _
    · exact MulZeroClass.mul_zero _
  have nil : t037.{u} := by
    intro A l r
    apply pe
    constructor
    · intro ex
      cases l with
      | nil => exact ⟨rfl,ex⟩
      | cons a t => change a :: (t ++ r) = [] at ex; cases ex
    · rintro ⟨rfl,rfl⟩
      rfl
  have app : t040.{u} := fun {_ _ _ _} => pe (@splitAppend _ _ _ _)
  have one : t046.{u} := by
    intro A a b
    exact pe ⟨fun w => (memberStep.mp w).elim id (fun t => nomatch t),fun w => memberStep.mpr (.inl w)⟩
  have ls : t048.{u} := schemeList pe
  refine ⟨fn,arithmetic_iff.mp (product z),(nineExact z fx d).mpr h.2.1,productNonzero m neg,?_,
    a,b,c,p,q,?_,nil,nil,i,app,app,neg,bit,app,?_,one,ls,cons app one,?_,ls,ls,
    productNonzero m neg,assoc,ls,s,one,m,x,y,g,schemeDivision pe d⟩
  · intro R inst st a
    have zero : star (0:R) = 0 := by
      have hz : star (star (0:R) + 0) = star (star (0:R)) :=
        congrArg star (AddZeroClass.add_zero _)
      rw [star_add,star_involutive,AddZeroClass.zero_add] at hz
      exact hz
    exact pe ⟨fun no e => no ((congrArg star e).trans zero),
      fun no e => no ((star_involutive a).symm.trans ((congrArg star e).trans zero))⟩
  · rintro P A ⟨a⟩
    exact pe ⟨fun f => f a,fun v _ => v⟩
  · intro A a
    exact pe ⟨fun w => (nomatch w),False.elim⟩
  intro A p q a
  apply pe
  constructor
  · exact fun f => ⟨f a (.inl rfl),fun b v => f b (.inr v)⟩
  exact fun f b r => r.elim (fun eq => Eq.mpr (congrArg p eq) f.1) (f.2 b)

def diagonalArchive : Prop := archive ∧ schemes.{u,u+1,u+1}

theorem archiveStrong (h : diagonalArchive.{u}) : detects.{u} := by
  have fn : t047.{u+1,u+1} := h.2.1
  apply detectExact.mpr
  exact ⟨(lower h.1.1).1,fun {A B f g} p => Eq.mpr (@fn A B f g) p⟩

theorem diagonalUnder (pe : identify) : diagonalArchive.{u} ↔ detects.{u} := by
  refine ⟨archiveStrong,?_⟩
  intro q
  obtain ⟨d,e⟩ := detectExact.mp q
  have h : archive := (archiveUnder pe).mpr (detectExact.mpr ⟨d,lowerSmall e⟩)
  have fn : t047.{u+1,u+1} := by
    intro A B f g
    exact pe ⟨fun t i => congrFun t i,fun p => e p⟩
  exact ⟨h,schemeUpper pe h fn (mixedFunction.{u,0} pe e)⟩

theorem arbitraryLevels (pe : identify) (q : detects.{max u v w}) :
    archive ∧ schemes.{u,v,w} := by
  obtain ⟨d,e⟩ := detectExact.mp q
  have h : archive := (archiveUnder pe).mpr (detectExact.mpr ⟨d,lowerSmall e⟩)
  have fn : t047.{v,w} := by
    intro A B f g
    exact pe ⟨fun t i => congrFun t i,sortMaps.{u,v,w} e⟩
  exact ⟨h,schemeUpper pe h fn (mixedFunction.{u,max v w} pe e)⟩

/-- Each old mark retains the name none and receives additional names.
    Every comparison reads the old marks. A test fixes every old name. -/
def nameTest {X : Type} (K : X → X → X → Prop) :=
  ∀ (A : Type u) (r : X × Option A → X × Option A),
    (∀ x, r (x,none) = (x,none)) →
    (∀ a, r (r a) = a) →
    (∀ x y z, K (r x).1 (r y).1 (r z).1 ↔ K x.1 y.1 z.1) →
    r ≠ (fun a => a) → ∃ a, r a ≠ a

theorem nameUpper {X : Type} (K : X → X → X → Prop) (q : detects.{u}) : nameTest.{u} K :=
  fun _ r _ twice _ diff => q r twice diff

theorem nameLower {X : Type} {K : X → X → X → Prop} (e : X)
    (q : nameTest.{u} K) : detects.{u} := by
  intro A f twice no
  let t : Option A → Option A := fun a => a.map f
  let r := fun a : X × Option A => (a.1,t a.2)
  have inv : ∀ a, r (r a) = a := by
    rintro ⟨x,_|a⟩
    · rfl
    exact congrArg (fun b : A => (x,some b)) (twice a)
  have diff : r ≠ (fun a => a) := by
    intro eq
    exact no (congrArg (fun g : X × Option A → X × Option A =>
      fun a : A => (g (e,some a)).2.getD a) eq)
  obtain ⟨⟨x,_|a⟩,mov⟩ := q A r (fun _ => rfl) inv (fun _ _ _ => Iff.rfl) diff
  · exact (mov rfl).elim
  exact ⟨a,fun eq => mov (congrArg (fun b => (x,some b)) eq)⟩

theorem nameExact {X : Type} (K : X → X → X → Prop) (e : X) :
    nameTest.{u} K ↔ eliminate ∧ dependentExt.{u} :=
  (show nameTest.{u} K ↔ detects.{u} from ⟨nameLower e,nameUpper K⟩).trans detectExact

theorem nameCalibration (pe : identify) {X : Type} (K : X → X → X → Prop) (e : X) :
    diagonalArchive.{u} ↔ nameTest.{u} K :=
  (diagonalUnder pe).trans ⟨nameUpper K,nameLower e⟩

def mapDiagonals : Prop :=
  ∀ {A : Type} {B : A → Type} (f : ∀ a, B a), diagEq f = (∀ a, diagEq (f a))

/-- The same separation without assuming propositional extensionality.
    This list consists of the remaining literal tests. -/
def literalTests : Prop :=
  five ∧ t001.{0} ∧ mapDiagonals ∧ mixedLabels ∧
  anchors ∧ proofRule ∧ emptySections ∧ languageRows ∧ arrows ∧
  neutral ∧ longRuns ∧ (∀ x : Expr, diagEq x = (true=true)) ∧
  (∀ {k : Kind} (t : Construction k), diagEq t = leafTest t) ∧
  zeroLaw ∧ natEnds ∧ thinFinite

theorem constantControls (h : detects.{0}) (z : t001.{0}) : controls := by
  intro P B x y no
  have p : P := detectDNE h _ (fun np => no (detectMaps h (fun a => (np a.down).elim)))
  have diff : x ≠ y := fun e => no (congrArg (fun b => fun _ : PLift P => b) e)
  exact ⟨⟨p⟩,falsePair z diff⟩

theorem positiveMaps (h : detects.{0}) (f : mapDiagonals) : positiveSections := by
  intro A B x y eq
  obtain rfl := detectMaps h eq
  exact f x

theorem exactCalibration {X : Type} (K : X → X → X → Prop) (e : X) :
    archive ↔ nameTest.{0} K ∧ literalTests := by
  refine Iff.trans combinedExact.symm ?_
  constructor
  · rintro ⟨b,w,p,m,r⟩
    obtain ⟨z,u,d⟩ := (sectionExact b.1).mpr ⟨w,p,m⟩
    exact ⟨(nameExact K e).mpr ⟨d,ruleExt u⟩,b,z,fun f => @u _ _ f f,m,r⟩
  rintro ⟨t,b,z,f,m,r⟩
  have h : detects.{0} := nameLower e t
  exact ⟨b,constantControls h z,positiveMaps h f,m,r⟩

/-- If propositional extensionality is granted, the literal part
    follows from the same test for moving names. -/
theorem literalConsequence (pe : identify) {X : Type}
    (K : X → X → X → Prop) (e : X) (t : nameTest.{0} K) : literalTests :=
  ((exactCalibration K e).mp ((archiveUnder pe).mpr (nameLower e t))).2

/-- A moved name need not change any entry, even if the other
    arguments are held fixed. This uses one extra Boolean label. -/
theorem invisibleMove {X : Type} (K : X → X → X → Prop) (e : X) :
    ∃ r : X × Option Bool → X × Option Bool,
      (∀ x, r (x,none) = (x,none)) ∧ (∀ a, r (r a) = a) ∧
      r ≠ (fun a => a) ∧ r (e,some false) = (e,some true) ∧
      ∀ x y z, K (r x).1 y.1 z.1 = K x.1 y.1 z.1 ∧
        K x.1 (r y).1 z.1 = K x.1 y.1 z.1 ∧
        K x.1 y.1 (r z).1 = K x.1 y.1 z.1 ∧
        K (r x).1 (r y).1 (r z).1 = K x.1 y.1 z.1 := by
  let r (a : X × Option Bool) := (a.1,a.2.map Bool.not)
  refine ⟨r,fun _ => rfl,?_,?_,rfl,fun _ _ _ => ⟨rfl,rfl,rfl,rfl⟩⟩
  · rintro ⟨x,_|b⟩
    · rfl
    cases b <;> rfl
  intro eq
  have bad : true=false :=
    congrArg (fun f : X × Option Bool → X × Option Bool =>
      (f (e,some false)).2.getD false) eq
  exact Bool.noConfusion bad
