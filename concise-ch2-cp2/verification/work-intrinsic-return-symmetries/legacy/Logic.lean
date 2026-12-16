
open CompatibleCertificate
open Drk.Logicality.NativeArithmetic

theorem boolOr (law : t034) : t070 := by
  intro x y
  let a : Expr := .select (fun _ => x)
  let b : Expr := .select (fun _ => y)
  let ρ : Nat → Nat := fun _ => 0
  exact (law (.join a b) 0 false ρ).symm.trans
    (congrArg₂ And (law a 0 false ρ) (law b 0 false ρ))

theorem boolAnd (law : t034) (x y : Bool) :
    ((x && y) = true) = (x = true ∧ y = true) := by
  let a : Expr := .select (fun _ => x)
  let b : Expr := .select (fun _ => y)
  let ρ : Nat → Nat := fun _ => 0
  exact (law (.meet a b) 0 true ρ).symm.trans
    (congrArg₂ And (law a 0 true ρ) (law b 0 true ρ))

theorem leftFalse (app : t040.{0}) (nil : t045.{0}) (single : t046.{0})
    {A : Type} (x y : A) : (False ∨ x = y) = (x = y) :=
  (congrArg₂ Or (@nil A x).symm (@single A x y).symm).trans
    ((@app A x [] [y]).symm.trans (@single A x y))

theorem rightFalse (app : t040.{0}) (nil : t045.{0}) (single : t046.{0})
    {A : Type} (x y : A) : (x = y ∨ False) = (x = y) :=
  (congrArg₂ Or (@single A x y).symm (@nil A x).symm).trans
    ((@app A x [y] []).symm.trans (@single A x y))

theorem atomTest (law : t034) (app : t040.{0}) (nil : t045.{0}) (single : t046.{0})
    (zero : t001.{0}) : t035 := by
  intro a b i ρ
  refine (congrArg₂ Or
    (congrArg₂ And (law a i true ρ) (law b i true ρ))
    (congrArg₂ And (law a i false ρ) (law b i false ρ))).trans ?_
  refine (congrArg₂ Or (boolAnd law _ _).symm (@boolOr law _ _).symm).trans ?_
  have ft : (false=true) = False := falsePair zero (fun e => Bool.noConfusion e)
  have tf : (true=false) = False := falsePair zero (fun e => Bool.noConfusion e)
  cases bit a i <;> cases bit b i
  · exact (congrArg (fun P => P ∨ false=false) ft).trans (leftFalse app nil single false false)
  · exact (congrArg (fun P => false=true ∨ P) tf).trans (rightFalse app nil single false true)
  · exact (congrArg (fun P => P ∨ true=false) ft).trans (leftFalse app nil single true false)
  · exact (congrArg (fun P => true=true ∨ P) tf).trans (rightFalse app nil single true true)

def eliminate : Prop := ∀ P : Prop, ¬¬P → P

theorem splitTruth (d : eliminate) (P : Prop) : P ∨ ¬P :=
  d _ (fun n => n (.inr (fun p => n (.inl p))))

theorem divide (d : eliminate) (zero : t001.{0}) (prod : t079.{0}) : t111.{0} := by
  intro G _ a b
  refine (congrArg (fun c : G => c=0) (DivInvMonoid.div_eq_mul_inv a b)).trans ?_
  refine (@prod G _ ⟨fun {x y} eq => ?_⟩ a b⁻¹).trans ?_
  · cases splitTruth d (x=0) with
    | inl h => exact .inl h
    | inr hx => exact .inr (d _ (fun hy => mulNZ hx hy eq))
  · apply congrArg (fun P => a=0 ∨ P)
    cases splitTruth d (b=0) with
    | inl h => exact congrArg (fun c : G => c=0) ((congrArg (fun x : G => x⁻¹) h).trans (GroupWithZero.inv_zero.trans h.symm))
    | inr h => exact (falsePair zero (invNZ h)).trans (falsePair zero h).symm

def smaller : Prop :=
    t001.{0} ∧ t031 ∧ t032 ∧ t033 ∧ t034 ∧ t036.{1} ∧ t037.{0} ∧
    t039 ∧ t040.{0} ∧ t042 ∧ t043 ∧ t045.{0} ∧ t046.{0} ∧ t047.{1,1} ∧ t048.{0} ∧
    t050.{0} ∧ t054 ∧ t079.{0} ∧ t087 ∧ t088 ∧ t089 ∧ eliminate

theorem logical : smaller ↔ filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual := by
  refine Iff.trans ?_ joint
  constructor
  · rintro ⟨z,a,b,c,p,k,e,f,g,h,i,j,m,u,v,w,x,y,r,s,t,d⟩
    exact ⟨z,a,b,c,p,atomTest p g j m z,k,e,f,g,h,i,j,m,u,v,w,x,boolOr p,y,r,s,t,divide d z y⟩
  · rintro ⟨z,a,b,c,p,_,k,e,f,g,h,i,j,m,u,v,w,x,_,y,r,s,t,q⟩
    exact ⟨z,a,b,c,p,k,e,f,g,h,i,j,m,u,v,w,x,y,r,s,t,Recovery.positive ⟨k,q⟩⟩

def identify : Prop := ∀ {P Q : Prop}, (P ↔ Q) → P = Q

theorem boolean (e : identify) (a b : Bool) :
    ((a && b) = true) = (a = true ∧ b = true) ∧
    ((a && b) = false) = (a = false ∨ b = false) ∧
    ((a || b) = true) = (a = true ∨ b = true) ∧
    ((a || b) = false) = (a = false ∧ b = false) := by
  refine ⟨e ?_,e ?_,e ?_,e ?_⟩ <;> cases a <;> cases b <;> decide

theorem polarityRule (e : identify) : t034 := by
  intro a i flag ρ
  induction a generalizing flag with
  | select m =>
    cases flag
    · change (¬(m i).toNat = (1:Nat)) = (m i = false)
      apply e
      cases m i <;> decide
    · change ((m i).toNat = (1:Nat)) = (m i = true)
      apply e
      cases m i <;> decide
  | meet a b x y =>
    cases flag with
    | true => exact (congrArg₂ And (x true) (y true)).trans (boolean e (bit a i) (bit b i)).1.symm
    | false => exact (congrArg₂ Or (x false) (y false)).trans (boolean e (bit a i) (bit b i)).2.1.symm
  | join a b x y =>
    cases flag with
    | true => exact (congrArg₂ Or (x true) (y true)).trans (boolean e (bit a i) (bit b i)).2.2.1.symm
    | false => exact (congrArg₂ And (x false) (y false)).trans (boolean e (bit a i) (bit b i)).2.2.2.symm

theorem listRule (e : identify) : t048.{0} := by
  intro A p l
  induction l with
  | nil => exact e ⟨fun _ _ h => (nomatch h),fun _ => rfl⟩
  | cons a l ih =>
    refine (boolean e (p a) (l.all p)).1.trans ?_
    apply e
    constructor
    · rintro ⟨u,v⟩ b h
      cases h with
      | head => exact u
      | tail _ t => exact Eq.mp ih v b t
    · exact fun h => ⟨h _ (.head _),Eq.mpr ih (fun b m => h b (.tail _ m))⟩

theorem upper (e : identify) (d : eliminate) (f : dependentExt.{0}) : smaller := by
  refine ⟨?_,?_,?_,?_,polarityRule e,?_,?_,?_,?_,?_,?_,?_,?_,?_,listRule e,?_,?_,?_,?_,?_,?_,d⟩
  · intro A _ _ _
    exact e ⟨NeZero.ne _,False.elim⟩
  · intro a b c g
    apply e
    exact ⟨fun h => by cases h; exact ⟨rfl,rfl⟩,fun ⟨x,y⟩ => congrArg₂ Expr.join x y⟩
  · intro a b c g
    apply e
    exact ⟨fun h => by cases h; exact ⟨rfl,rfl⟩,fun ⟨x,y⟩ => congrArg₂ Expr.meet x y⟩
  · intro a b
    apply e
    exact ⟨fun h => by cases h; rfl,congrArg Expr.select⟩
  · intro b A h
    cases h with
    | intro a => exact e ⟨fun g => g a,fun p _ => p⟩
  · intro A l r
    apply e
    constructor
    · intro h
      cases l with
      | nil => exact ⟨rfl,h⟩
      | cons a t => change a :: (t ++ r) = [] at h; cases h
    · rintro ⟨rfl,rfl⟩
      rfl
  · exact fun i j xs => e (ConstructiveScope.mem_removeRegister i j xs)
  · intro A a l r
    exact e (@splitAppend A a l r)
  · intro p q
    exact e ⟨fun n => ⟨fun x => n (.inl x),fun y => n (.inr y)⟩,fun h u => u.elim h.1 h.2⟩
  · exact fun i xs => e (ConstructiveScope.not_member_iff i xs)
  · intro A a
    exact e ⟨fun h => (nomatch h),False.elim⟩
  · intro A a b
    apply e
    exact ⟨fun h => (memberStep.mp h).elim id (fun t => nomatch t),fun x => memberStep.mpr (.inl x)⟩
  · intro A B x y
    exact e ⟨fun h i => congrFun h i,fun h => f h⟩
  · intro A p q a
    apply e
    constructor
    · exact fun h => ⟨h a (.inl rfl),fun b v => h b (.inr v)⟩
    · exact fun h b r => r.elim (fun eq => Eq.mpr (congrArg p eq) h.1) (h.2 b)
  · intro a b c
    exact e ⟨fun p => ⟨p.1.1,p.1.2,p.2⟩,fun p => ⟨⟨p.1,p.2.1⟩,p.2.2⟩⟩
  · intro A _ _ a b
    refine e ⟨fun h => NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero h,?_⟩
    rintro (rfl|rfl)
    · exact MulZeroClass.zero_mul _
    · exact MulZeroClass.mul_zero _
  · intro a b
    apply e
    exact ⟨fun h => by cases h; rfl,congrArg ProjectiveArithmetic.Construction.atom⟩
  · intro a b c g
    apply e
    exact ⟨fun h => by cases h; exact ⟨rfl,rfl⟩,fun ⟨x,y⟩ => congrArg₂ ProjectiveArithmetic.Construction.join x y⟩
  · intro a b c g
    apply e
    exact ⟨fun h => by cases h; exact ⟨rfl,rfl⟩,fun ⟨x,y⟩ => congrArg₂ ProjectiveArithmetic.Construction.meet x y⟩

theorem lower (all : filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual) :
    eliminate ∧ dependentExt.{0} := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,f,_,_,_,_,_,_,_,d⟩ := logical.mpr all
  exact ⟨d,ruleExt f⟩

theorem exactUnder (e : identify) :
    (eliminate ∧ dependentExt.{0}) ↔ filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual :=
  ⟨fun p => logical.mp (upper e p.1 p.2),lower⟩
