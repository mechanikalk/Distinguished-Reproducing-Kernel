namespace Concise.Screen
open LogicalStrength Tagged HelperLogic
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint
universe u v w
variable {X : Type} {K : X → X → X → Prop} {e f o : X}


/-- A single-index instance of the quantified extraction rule
    absorbs any redundant implication. -/
theorem absorb (cut : raw27.{1}) (arrow : raw15.{0}) (small : raw15.{1}) (P Q : Prop) :
    (P ∧ (Q → P)) = P := by
  have h := @cut Unit (fun _ => P) (fun _ => Q) ()
  have r : (∀ _ : Unit, Q → P) = (Q → P) := @small _ Unit ⟨()⟩
  have l : (∀ i : Unit, i=() ∨ Q → P) = P :=
    (@small _ Unit ⟨()⟩).trans (@arrow P (()=() ∨ Q) ⟨.inl rfl⟩)
  exact (congrArg (And P) r.symm).trans (h.symm.trans l)

theorem empty_domain (ins : instances.{u}) (ex : extra) (finite : raw24)
    {Q : Prop} (no : ¬Q) (P : Prop) : (Q → P) = (¬False) := by
  obtain ⟨k,nh,_,emp,_,ar,_,allB⟩ := ins
  have neg : negativeEquality.{0} := two_exact.mp k
  have right := right_unit ex.2.1 nh finite allB emp neg
  have unit (A : Prop) := (commute ex.2.2.1 ex.1 nh finite ex.2.1 ar neg right
    (¬False) A).trans (right A)
  have fn : pointwise.{0,1} := logic23obstruction.mp (function_logical ar)
  have eq : (fun _ : Q => P) = (fun _ : Q => ¬False) := fn (fun i => (no i).elim)
  exact (congrArg (fun b : Q → Prop => ∀ q, b q) eq).trans
    ((unit _).symm.trans (absorb ex.2.2.1 ex.1 nh _ _))

theorem opposite_exact (ins : instances.{u}) (ex : extra) (finite : raw24)
    (weak : weakExcluded) (P Q : Prop) : (¬P)=(¬Q) ↔ ((¬P) ↔ (¬Q)) := by
  refine ⟨fun h => ⟨Eq.mp h,Eq.mpr h⟩,?_⟩
  intro t
  rcases weak P with no|nn
  · exact (empty_domain ins ex finite no False).trans (empty_domain ins ex finite (t.mp no) False).symm
  have h := neg_collapses (two_exact.mp ins.1) ins.2.2.2.2.2.1
  exact ((h P).mpr nn).trans ((h Q).mpr (fun nq => nn (t.mpr nq))).symm

theorem demorgan (ins : instances.{u}) (ex : extra) (finite : raw24)
    (weak : weakExcluded) : raw19 := by
  obtain ⟨k,nh,_,emp,_,ar,_,allB⟩ := id ins
  have neg : negativeEquality.{0} := two_exact.mp k
  have right := right_unit ex.2.1 nh finite allB emp neg
  have nx := neg_collapses neg ar
  intro P Q
  rcases weak Q with no|nn
  · exact ((opposite_exact ins ex finite weak (P ∨ Q) P).mpr
      ⟨fun h p => h (.inl p),fun h v => v.elim h no⟩).trans
      ((right _).symm.trans (congrArg (And (¬P)) (empty_domain ins ex finite no False).symm))
  have e : (¬ (P ∨ Q)) = False := (nx _).mpr (fun a => nn (fun q => a (.inr q)))
  apply Eq.trans e
  apply Eq.symm
  apply Eq.trans (congrArg (And (¬P)) ((nx _).mpr nn))
  rcases weak P with no|np
  · exact (congrArg (fun A => And A False) (empty_domain ins ex finite no False)).trans
      ((commute ex.2.2.1 ex.1 nh finite ex.2.1 ar neg right _ _).trans (right _))
  exact (congrArg (fun A => And A False) ((nx _).mpr np)).trans (duplicate nh finite _)


/-- The zero-product identity tested only when both inputs are zero. -/
def zeroCopy : Prop :=
  ∀ {M : Type u} [MulZeroClass M] [NoZeroDivisors M],
    ((0:M)=0 ∨ (0:M)=0) = ((0:M)=0)

theorem copy_exact (d : splitEq.{u}) (k : raw01.{u}) (app : raw18.{u})
    (emp : raw21.{u}) (one : raw22.{u}) : raw31.{u} ↔ zeroCopy.{u} := by
  have neg : negativeEquality.{u} := two_exact.mp k
  constructor
  · intro h M m z
    exact (@h M m z 0 0).symm.trans (congrArg (fun a : M => a=0) (m.zero_mul 0))
  intro h M m z a b
  have nil := @emp M (0:M)
  have hit := @one M (0:M) (0:M)
  rcases d a 0 with ha|ha <;> rcases d b 0 with hb|hb
  · subst a
    subst b
    exact (congrArg (fun x : M => x=0) (m.zero_mul 0)).trans (@h M m z).symm
  · subst a
    exact (congrArg (fun x : M => x=0) (m.zero_mul b)).trans
      (hit.symm.trans ((@app M (0:M) [0] []).trans (congrArg₂ Or hit (nil.trans (neg hb).symm))))
  · subst b
    exact (congrArg (fun x : M => x=0) (m.mul_zero a)).trans
      (hit.symm.trans ((@app M (0:M) [] [0]).trans (congrArg₂ Or (nil.trans (neg ha).symm) hit)))
  have ne : a*b ≠ 0 := fun eq => (z.eq_zero_or_eq_zero_of_mul_eq_zero eq).elim ha hb
  exact (neg ne).trans (nil.symm.trans ((@app M (0:M) [] []).trans
    (congrArg₂ Or (nil.trans (neg ha).symm) (nil.trans (neg hb).symm))))

/-- The additional cost of recovering list quantification in arbitrary
    universes is a single constant quantifier test. -/
def vacuous : Prop := ∀ α : Type u, (∀ _ : α, ¬False) = (¬False)

theorem list_exact (t : (true=true) = (¬False)) (ar : raw23.{0,1}) (app : raw18.{u}) (one : raw22.{u}) (emp : raw21.{u})
    (pol : raw13) (cut : raw27.{u+1}) (fn : raw23.{u+1,1}) :
    raw25.{u} ↔ vacuous.{u} := by
  have ext : pointwise.{u+1,1} := logic23obstruction.mp (function_logical fn)
  have z (α : Type u) (p : α → Bool) :
      (∀ x, x ∈ ([] : List α) → p x=true) = (∀ _ : α, ¬False) := by
    apply congrArg (fun F : α → Prop => ∀ i, F i)
    exact ext (fun i => (congrArg (fun P => P → p i=true) (@emp α i)).trans (empty_arrow ar _))
  constructor
  · intro h α
    exact (z α (fun _ => true)).symm.trans ((@h α (fun _ => true) []).symm.trans t)
  intro h α p l
  induction l with
  | nil => exact t.trans ((h α).symm.trans (z α p).symm)
  | cons a l ih =>
    have shift : (∀ x, x ∈ a::l → p x=true) = (∀ x, x=a ∨ x ∈ l → p x=true) := by
      apply congrArg (fun F : α → Prop => ∀ i, F i)
      exact ext (fun i => congrArg (fun P => P → p i=true) (@cons_rule app one α a l i))
    exact (boolean_and pol (p a) (l.all p)).symm.trans
      ((congrArg (And (p a=true)) ih).trans
        ((@cut α (fun i => p i=true) (fun i => i ∈ l) a).symm.trans shift.symm))


open CompatibleCertificate

def literals : Prop := (false=false) = (¬False) ∧ ((1:Nat)=1) = (true=true)

theorem polarity_exact (k : raw01.{0}) (nh : raw15.{1}) (app : raw18.{0}) (emp : raw21.{0})
    (single : raw22.{0}) (ar : raw23.{0,1}) (ex : extra) (fin : raw24) (vac : vacuous.{0})
    (tt : (true=true) = (¬False)) : raw13 ↔ literals := by
  have neg : negativeEquality.{0} := two_exact.mp k
  constructor
  · intro pol
    exact ⟨boolean_zero neg pol,pol (.select (fun _ => true)) 0 true (fun _ => 0)⟩
  rintro ⟨ff,num⟩
  have tf : (true=false)=False := neg (fun h => Bool.noConfusion h)
  have ft : (false=true)=False := neg (fun h => Bool.noConfusion h)
  have pos (x : Bool) : (x.toNat=1)=(x=true) := by
    cases x
    · exact (neg (show (0:Nat) ≠ 1 from fun h => Nat.noConfusion h)).trans ft.symm
    exact num
  have minus (x : Bool) : (¬(x.toNat=1))=(x=false) := by
    cases x
    · exact (congrArg Not ((pos false).trans ft)).trans ff.symm
    exact (neg_false neg ar _ (show (1:Nat)=1 from rfl)).trans tf.symm
  have n (x : Bool) : (x=false)=((!x)=true) := by
    cases x
    · exact ff.trans tt.symm
    exact tf.trans ft.symm
  have right (P : Prop) : (P ∧ ¬False) = P := by
    have ext : pointwise.{1,1} := logic23obstruction.mp (function_logical ex.2.1)
    have z : (∀ _ : Fin 0, P) = (¬False) := by
      apply Eq.trans _ (vac (Fin 0))
      apply congrArg (fun F : Fin 0 → Prop => ∀ i, F i)
      exact ext (fun i => False.elim (Nat.not_lt_zero _ i.isLt))
    exact ((@fin 0 (fun _ => P)).trans (congrArg (And P) z)).symm.trans
      (@nh P (Fin 1) ⟨0⟩)
  have a (x y : Bool) : ((x=true) ∧ (y=true)) = ((x && y)=true) := by
    cases x <;> cases y
    · exact duplicate nh fin _
    · exact (congrArg (And (false=true)) tt).trans (right _)
    · exact (commute ex.2.2.1 ex.1 nh fin ex.2.1 ar neg right _ _).trans
        ((congrArg (And (false=true)) tt).trans (right _))
    exact duplicate nh fin _
  have hit := @single Bool true true
  have nil := (@emp Bool true).trans ft.symm
  have d (x y : Bool) : ((x=true) ∨ (y=true)) = ((x || y)=true) := by
    cases x <;> cases y
    · exact (congrArg₂ Or nil.symm nil.symm).trans ((@app Bool true [] []).symm.trans nil)
    · exact (congrArg₂ Or nil.symm hit.symm).trans ((@app Bool true [] [true]).symm.trans hit)
    · exact (congrArg₂ Or hit.symm nil.symm).trans ((@app Bool true [true] []).symm.trans hit)
    exact (congrArg₂ Or num.symm num.symm).trans ((or_duplicate ex.2.2.2 1).trans num)
  have an (x y : Bool) : ((x=false) ∧ (y=false)) = ((x || y)=false) := by
    have h : ((!x) && (!y)) = (!(x || y)) := by cases x <;> cases y <;> rfl
    exact (congrArg₂ And (n x) (n y)).trans
      ((a _ _).trans ((congrArg (fun b => b=true) h).trans (n _).symm))
  have dn (x y : Bool) : ((x=false) ∨ (y=false)) = ((x && y)=false) := by
    have h : ((!x) || (!y)) = (!(x && y)) := by cases x <;> cases y <;> rfl
    exact (congrArg₂ Or (n x) (n y)).trans
      ((d _ _).trans ((congrArg (fun b => b=true) h).trans (n _).symm))
  intro t i b ρ
  induction t with
  | select m =>
    cases b
    · exact minus (m i)
    exact pos (m i)
  | join x y p q =>
    cases b
    · exact (congrArg₂ And p q).trans (an _ _)
    exact (congrArg₂ Or p q).trans (d _ _)
  | meet x y p q =>
    cases b
    · exact (congrArg₂ Or p q).trans (dn _ _)
    exact (congrArg₂ And p q).trans (a _ _)

/-- Quantified extraction and function equality at the list index sort. -/
def transport : Prop := raw27.{u+1} ∧ raw23.{u+1,1}

/-- The six extra instantiations, with the product rule at
    level zero replaced by its diagonal case. -/
def localRules : Prop := raw15.{0} ∧ raw23.{1,1} ∧ raw27.{1} ∧ zeroCopy.{0} ∧ transport.{u}

def retained (K : X → X → X → Prop) : Prop :=
  raw01.{0} ∧ raw15.{1} ∧ raw18.{0} ∧ raw21.{0} ∧ raw22.{0} ∧ raw23.{0,1} ∧ raw23.{1,u+1} ∧
  (true=true) = (¬False) ∧ vacuous.{0} ∧ localRules.{u} ∧ raw01.{u} ∧ literals ∧ raw15.{u} ∧ raw18.{u} ∧
  raw21.{u} ∧ raw22.{u} ∧ raw23.{v,w} ∧ raw24 ∧ raw27.{u} ∧
  vacuous.{u} ∧ zeroCopy.{u} ∧ certificate ∧ projective ∧
  separatesMaps.{1,u+1} K ∧ (∃ A, assigns K A)

theorem reduction (whole : WholeComparison K) :
    (historical.{u,v,w} ∧ extra) ∧ transport.{u} ↔ retained.{u,v,w} K := by
  obtain ⟨e,f,o,test,prod⟩ := whole.trial
  have s := (whole.returns test prod).source
  apply Iff.trans (and_congr compress Iff.rfl)
  constructor
  · rintro ⟨⟨l,ex,k,pol,arr,app,_,emp,one,fn,fin,allB,cut,product,div,cert,tree⟩,tr⟩
    obtain ⟨n,nh,a,b,c,ar,vec,base⟩ := id l
    have tt := boolean_one (two_exact.mp n) nh base b
    have vac := (list_exact tt ar a c b pol ex.2.2.1 ex.2.1).mp base
    have d : splitEq.{u} := exact_forces_split vec div
    have nine := nine_exact.mpr ⟨logic23obstruction.mp (function_logical vec),d⟩
    obtain ⟨maps,coverage⟩ := (nine_table whole).mp nine
    exact ⟨n,nh,a,b,c,ar,vec,tt,vac,⟨ex.1,ex.2.1,ex.2.2.1,(copy_exact (lower_split d) n a b c).mp ex.2.2.2,tr⟩,
      k,(polarity_exact n nh a b c ar ex fin vac tt).mp pol,arr,app,emp,one,fn,fin,cut,(list_exact tt ar app one emp pol tr.1 tr.2).mp allB,
      (copy_exact d k app emp one).mp product,cert,tree,maps,(existence s).mpr coverage⟩
  rintro ⟨n,nh,a,b,c,ar,vec,tt,vac0,⟨arr0,fn1,cut1,zero0,tr⟩,k,lit,arr,app,emp,one,fn,fin,cut,vac,zero,cert,tree,maps,model⟩
  have coverage := (existence s).mp model
  have d : splitEq.{u} := (nine_exact.mp ((nine_table whole).mpr ⟨maps,coverage⟩)).2
  have ex : extra := ⟨arr0,fn1,cut1,(copy_exact (lower_split d) n a b c).mpr zero0⟩
  have pol : raw13 := (polarity_exact n nh a b c ar ex fin vac0 tt).mpr lit
  have l : instances.{u} := ⟨n,nh,a,b,c,ar,vec,(list_exact tt ar a c b pol cut1 fn1).mpr vac0⟩
  have product : raw31.{u} := (copy_exact d k app emp one).mpr zero
  exact ⟨⟨l,ex,k,pol,arr,app,demorgan l ex fin ((negative_exact s).mp coverage),
    emp,one,fn,fin,(list_exact tt ar app one emp pol tr.1 tr.2).mpr vac,cut,product,
    (division_relative vec k product).mpr d,cert,tree⟩,tr⟩

end Concise.Screen
