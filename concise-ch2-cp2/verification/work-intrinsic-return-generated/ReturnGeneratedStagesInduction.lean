import ReturnGeneratedStagesBase


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base Concise.FieldModel.Ordered

/-- An induction principle for arbitrary predicates on a ground field.
    A root step takes the nonnegative root of an already generated square. -/
def ge_induction (G : Type) [Base G] : Prop :=
  ∀ U : G → Prop, U Base.zero → U Base.one →
    (∀ {a b}, U a → U b → U (a+b)) →
    (∀ {a}, U a → U (-a)) →
    (∀ {a b}, U a → U b → U (a*b)) →
    (∀ {a}, U a → a ≠ Base.zero → U (Base.inv a)) →
    (∀ {a}, U (a*a) → Base.pos a → U a) → ∀ a, U a

theorem ge_rational_induction : ge_induction Rational.Q := by
  intro U z o add neg mul inv _ x
  have nat (n : Nat) : U (cu_nat n) := by
    induction n with
    | zero => exact z
    | succ n ih =>
      rw [cu_nat_add]
      exact add ih o
  obtain ⟨a,b,e⟩ := cu_clear x
  have d := cu_nat_nz (cu_den_pos x)
  have h : U (cu_nat (cu_den x) * x) := e.symm ▸ add (nat a) (neg (nat b))
  have k := mul h (inv (nat _) d)
  rw [mulC (cu_nat _) x,mulA,mulI d,mul1] at k
  exact k

variable {G H : Type} [Base G] [Base H]

/-- For any predicate satisfying the induction rules, the predicate
    already holds throughout the image of a generated ordered subfield. -/
theorem ge_induction_image (g : ge_induction G) (i : Emb G H)
    (pos : ∀ a, Base.pos a → Base.pos (i.send a)) (U : H → Prop)
    (z : U Base.zero) (o : U Base.one)
    (add : ∀ {a b}, U a → U b → U (a+b)) (neg : ∀ {a}, U a → U (-a))
    (mul : ∀ {a b}, U a → U b → U (a*b))
    (inv : ∀ {a}, U a → a ≠ Base.zero → U (Base.inv a))
    (root : ∀ {a}, U (a*a) → Base.pos a → U a) : ∀ a, U (i.send a) := by
  refine g (fun a => U (i.send a)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eq.mpr (congrArg U i.zero) z
  · exact Eq.mpr (congrArg U i.one) o
  · exact fun {a b} x y => Eq.mpr (congrArg U (i.add a b)) (add x y)
  · exact fun {a} x => Eq.mpr (congrArg U (i.neg a)) (neg x)
  · exact fun {a b} x y => Eq.mpr (congrArg U (i.mul a b)) (mul x y)
  · exact fun {a} x d => Eq.mpr (congrArg U (i.inv a)) (inv x (fun e => d (i.inj (e.trans i.zero.symm))))
  exact fun {a} x h => root (i.mul a a ▸ x) (pos a h)

/-- The new generator has the chosen sign, and its square belongs
    to the preceding field. Every extension element is a + b times it. -/
theorem ge_quadratic_induction (s : Total G) (D : Rad G) (g : ge_induction G) :
    ge_induction (Ext s D) := by
  intro U z o add neg mul inv root x
  have old := ge_induction_image g (emb s D) (fun a => (cone_emb D a).mpr)
    U z o add neg mul inv root
  let r := (Ext.mk Base.zero Base.one : Ext s D)
  have pos : Base.pos r := by
    change Cone D Base.zero Base.one
    refine .inr ⟨nn_one,?_⟩
    have e : -(Quadratic.norm D.d Base.zero Base.one) = D.d := by bring_nf [Quadratic.norm]
    rw [e]
    exact D.nd
  have rr : U (r*r) := (adjoined s D).symm ▸ old D.d
  have k := add (old x.re) (mul (old x.im) (root rr pos))
  have ex : (emb s D).send x.re + (emb s D).send x.im * r = x := by
    change plus (lift s D x.re) (times (lift s D x.im) r) = x
    apply Concise.FieldModel.Ordered.coordinates <;>
      dsimp only [plus,lift,times,r] <;> bring_nf
  exact ex ▸ k

theorem ge_insert_induction (A : Floor) (x : A.L.F) (g : ge_induction A.L.F) :
    ge_induction (insertRoot A x).B.L.F := by
  let P : Insertion A x → Prop := fun d => ge_induction d.B.L.F
  change P (insertRoot A x)
  unfold insertRoot
  dsimp only
  split
  · cases Roots.find x with
    | inl y => exact g
    | inr m => exact ge_quadratic_induction A.order ⟨x,by assumption,m.down⟩ g
  exact g

theorem ge_both_induction (A : Floor) (x : A.L.F) (g : ge_induction A.L.F) :
    ge_induction (both A x).B.L.F :=
  ge_insert_induction (insertRoot A x).B ((insertRoot A x).map.send (Base.one+x*x))
    (ge_insert_induction A x g)

theorem ge_stage_induction (n : Nat) : ge_induction (series.At n) := by
  induction n with
  | zero => exact ge_rational_induction
  | succ n ih =>
    exact ge_both_induction (Concise.FieldModel.Ordered.levels n).A
      ((Concise.FieldModel.Ordered.levels n).get n) ih

#print axioms ge_induction
#print axioms ge_rational_induction
#print axioms ge_induction_image
#print axioms ge_quadratic_induction
#print axioms ge_insert_induction
#print axioms ge_both_induction
#print axioms ge_stage_induction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
