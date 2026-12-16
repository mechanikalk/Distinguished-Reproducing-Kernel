import SixOrbit
import GrowthFraction

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld

/- Work with all ring maps into Ground, so the induction hypothesis
   restricts along the actual embedding of each quadratic step. -/
def StageImages (P : Ground → Prop) (F : Type) [Base F] : Prop :=
  ∀ i : F → Ground, i Base.zero = 𝟘 → i Base.one = 𝟙 →
    (∀ a b, i (a+b) = i a + i b) → (∀ a b, i (a*b) = i a * i b) →
    (∀ a, i (-a) = -(i a)) → ∀ x, P (i x)

theorem rational_images (P : Ground → Prop)
    (base : ∀ x : Ground, ∀ a b d : Nat, 0<d →
      Escape.num d*x = Escape.num a + -Escape.num b → P x) :
    StageImages P Rational.Q := by
  intro i iz io ia im ine x
  have hn (n : Nat) : i (Escape.stageNum Rational.Q n) = Escape.num n := by
    induction n with
    | zero => exact iz
    | succ n ih =>
      change i (Escape.stageNum Rational.Q n + Base.one) = Escape.num n + 𝟙
      rw [ia,ih,io]
  obtain ⟨a,b,d,hd,eq⟩ := fraction x
  apply base (i x) a b d hd
  have k := congrArg i eq
  rw [im,ia,ine,hn,hn,hn] at k
  exact k

theorem quadratic_split {F : Type} [Base F] (x : F)
    (h : ∀ r : F, r*r ≠ Base.one + x*x) (y : Quadratic.Ext x h) :
    y = (Quadratic.emb x h).send y.re +
      Quadratic.Ext.mk Base.zero Base.one * (Quadratic.emb x h).send y.im := by
  apply Quadratic.coordinates
  · change y.re = y.re + (Base.zero*y.im + (Base.one+x*x)*(Base.one*Base.zero))
    rw [Base.zero_mul,Base.mul_zero,Base.mul_zero,Base.add0,Base.add0]
  · change y.im = Base.zero + (Base.zero*Base.zero + Base.one*y.im)
    rw [Base.zero_mul,Base.one_mul,Base.zero_add,Base.zero_add]

theorem quadratic_images {P : Ground → Prop}
    (add : ∀ a b, P a → P b → P (a+b)) (mul : ∀ a b, P a → P b → P (a*b))
    (rad : ∀ x y, P x → y*y=𝟙+x*x → P y)
    {F : Type} [Base F] (ih : StageImages P F) (x : F)
    (h : ∀ r : F, r*r ≠ Base.one + x*x) : StageImages P (Quadratic.Ext x h) := by
  intro i iz io ia im ine y
  let e := Quadratic.emb x h
  have prev := ih (fun a => i (e.send a))
    ((congrArg i e.zero).trans iz) ((congrArg i e.one).trans io)
    (fun a b => (congrArg i (e.add a b)).trans (ia _ _))
    (fun a b => (congrArg i (e.mul a b)).trans (im _ _))
    (fun a => (congrArg i (e.neg a)).trans (ine _))
  let t : Quadratic.Ext x h := ⟨Base.zero, Base.one⟩
  have sq : i t * i t = 𝟙 + i (e.send x) * i (e.send x) := by
    have adj : t*t = e.send (Base.one + x*x) := Quadratic.adjoined x h
    rw [← im,adj,e.add,e.one,e.mul,ia,io,im]
  rw [quadratic_split x h y,ia,im]
  exact add _ _ (prev y.re) (mul _ _ (rad _ _ (prev x) sq) (prev y.im))

theorem request_images {P : Ground → Prop}
    (add : ∀ a b, P a → P b → P (a+b)) (mul : ∀ a b, P a → P b → P (a*b))
    (rad : ∀ x y, P x → y*y=𝟙+x*x → P y)
    (L : Level) (x : L.F) (ih : StageImages P L.F) :
    @StageImages P (request grow L x).target (request grow L x).base := by
  unfold request
  cases Roots.find (Base.one + x*x) with
  | inl _ => exact ih
  | inr h => exact quadratic_images add mul rad ih x h.down

/- Every value belongs to a finite stage. The radical rule only needs
   the square equation satisfied by that stage's adjoined element. -/
theorem ground_induction (P : Ground → Prop)
    (base : ∀ x : Ground, ∀ a b d : Nat, 0<d →
      Escape.num d*x = Escape.num a + -Escape.num b → P x)
    (add : ∀ a b, P a → P b → P (a+b)) (mul : ∀ a b, P a → P b → P (a*b))
    (rad : ∀ x y, P x → y*y=𝟙+x*x → P y) : ∀ x, P x := by
  have all (n : Nat) : StageImages P (stages grow rationalLevel n).L.F := by
    induction n with
    | zero => exact rational_images P base
    | succ n ih =>
      let S := stages grow rationalLevel n
      exact request_images add mul rad S.L (S.read n) ih
  intro x
  obtain ⟨n,a,rfl⟩ := closure.represent x
  exact all n (closure.atStage n) (closure.zero_at n).symm (closure.one_at n).symm
    (fun b c => (closure.at_add n b c).symm)
    (fun b c => (closure.at_mul n b c).symm)
    (fun b => (closure.at_neg n b).symm) a

#print axioms StageImages
#print axioms rational_images
#print axioms quadratic_split
#print axioms quadratic_images
#print axioms request_images
#print axioms ground_induction
end Concise.FieldModel.PhaseGrowth
