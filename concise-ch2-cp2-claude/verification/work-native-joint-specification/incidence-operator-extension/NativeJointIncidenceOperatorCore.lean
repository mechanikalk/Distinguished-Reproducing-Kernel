import NativeJointOperatorScalarsCore
set_option genInjectivity false

/-! A generated operator ring enlarged by a commuting halving operation.
The point group and the halving laws remain explicit premises here. The
separate meaning module instantiates halving with the literal carried
incidence construction, without changing the native proof checker. -/
namespace Concise.NativeJointIncidenceOperatorCore
open NativeJointOperatorScalarsCore
universe u

structure Halving {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G) where
  act : Point → Point
  additive : G.Additive act
  commutes_turn : ∀ x, J.act (act x) = act (J.act x)
  doubles : ∀ x, G.add (act x) (act x) = x

/-- Generated operator words, not an imported scalar carrier. -/
inductive Word where
  | zero | one | imag | half
  | neg : Word → Word
  | add : Word → Word → Word
  | mul : Word → Word → Word

namespace Word
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G) (H : Halving G J)

def act : Word → Point → Point
  | .zero, _ => G.zero
  | .one, x => x
  | .imag, x => J.act x
  | .half, x => H.act x
  | .neg a, x => G.neg (act a x)
  | .add a b, x => G.add (act a x) (act b x)
  | .mul a b, x => act a (act b x)

/-- The scalar equivalence is equality of its induced action, not syntactic equality. -/
def Equivalent (a b : Word) : Prop := ∀ x, act G J H a x = act G J H b x

theorem equivalent_refl (a : Word) : Equivalent G J H a a := fun _ => rfl
theorem equivalent_symm {a b : Word} (h : Equivalent G J H a b) : Equivalent G J H b a :=
  fun x => (h x).symm
theorem equivalent_trans {a b c : Word} (h : Equivalent G J H a b)
    (k : Equivalent G J H b c) : Equivalent G J H a c := fun x => (h x).trans (k x)

def actionSetoid : Setoid Word where
  r := Equivalent G J H
  iseqv := ⟨equivalent_refl G J H, equivalent_symm G J H, equivalent_trans G J H⟩

theorem neg_respects {a b : Word} (h : Equivalent G J H a b) :
    Equivalent G J H (.neg a) (.neg b) := fun x => congrArg G.neg (h x)

theorem add_respects {a b c d : Word} (h : Equivalent G J H a b) (k : Equivalent G J H c d) :
    Equivalent G J H (.add a c) (.add b d) := fun x => congrArgTwo G.add (h x) (k x)

theorem mul_respects {a b c d : Word} (h : Equivalent G J H a b) (k : Equivalent G J H c d) :
    Equivalent G J H (.mul a c) (.mul b d) := fun x =>
  (h (act G J H c x)).trans (congrArg (act G J H b) (k x))

theorem act_additive (a : Word) : G.Additive (act G J H a) := by
  induction a with
  | zero => intro x y; exact (G.zero_add G.zero).symm
  | one => intro x y; rfl
  | imag => exact J.additive
  | half => exact H.additive
  | neg a ih => intro x y; exact (congrArg G.neg (ih x y)).trans (G.neg_add_eq _ _)
  | add a b ha hb =>
    intro x y
    exact (congrArgTwo G.add (ha x y) (hb x y)).trans (G.add_four _ _ _ _)
  | mul a b ha hb =>
    intro x y
    exact (congrArg (act G J H a) (hb x y)).trans (ha _ _)

theorem act_zero (a : Word) : act G J H a G.zero = G.zero :=
  G.additive_zero (act_additive G J H a)

theorem act_neg (a : Word) (x : Point) : act G J H a (G.neg x) = G.neg (act G J H a x) :=
  G.additive_neg (act_additive G J H a) x

theorem commutes_turn (a : Word) (x : Point) :
    J.act (act G J H a x) = act G J H a (J.act x) := by
  induction a generalizing x with
  | zero => exact G.additive_zero J.additive
  | one => rfl
  | imag => rfl
  | half => exact H.commutes_turn x
  | neg a ih => exact (G.additive_neg J.additive _).trans (congrArg G.neg (ih x))
  | add a b ha hb => exact (J.additive _ _).trans (congrArgTwo G.add (ha x) (hb x))
  | mul a b ha hb => exact (ha _).trans (congrArg (act G J H a) (hb x))

theorem commutes_halving (a : Word) (x : Point) :
    H.act (act G J H a x) = act G J H a (H.act x) := by
  induction a generalizing x with
  | zero => exact G.additive_zero H.additive
  | one => rfl
  | imag => exact (H.commutes_turn x).symm
  | half => rfl
  | neg a ih => exact (G.additive_neg H.additive _).trans (congrArg G.neg (ih x))
  | add a b ha hb => exact (H.additive _ _).trans (congrArgTwo G.add (ha x) (hb x))
  | mul a b ha hb => exact (ha _).trans (congrArg (act G J H a) (hb x))

theorem act_commute (a b : Word) (x : Point) :
    act G J H a (act G J H b x) = act G J H b (act G J H a x) := by
  induction a generalizing x with
  | zero => exact (act_zero G J H b).symm
  | one => rfl
  | imag => exact commutes_turn G J H b x
  | half => exact commutes_halving G J H b x
  | neg a ih => exact (congrArg G.neg (ih x)).trans (act_neg G J H b _).symm
  | add a c ha hc => exact (congrArgTwo G.add (ha x) (hc x)).trans (act_additive G J H b _ _).symm
  | mul a c ha hc => exact (congrArg (act G J H a) (hc x)).trans (ha _)

/-- All commutative-ring equations are consequences of point addition/composition. -/
theorem add_assoc (a b c : Word) : Equivalent G J H (.add (.add a b) c) (.add a (.add b c)) :=
  fun _ => G.add_assoc _ _ _
theorem add_comm (a b : Word) : Equivalent G J H (.add a b) (.add b a) :=
  fun _ => G.add_comm _ _
theorem zero_add (a : Word) : Equivalent G J H (.add .zero a) a := fun _ => G.zero_add _
theorem add_zero (a : Word) : Equivalent G J H (.add a .zero) a := fun _ => G.add_zero _
theorem neg_add (a : Word) : Equivalent G J H (.add (.neg a) a) .zero := fun _ => G.neg_add _
theorem add_neg (a : Word) : Equivalent G J H (.add a (.neg a)) .zero := fun _ => G.add_neg _
theorem mul_assoc (a b c : Word) : Equivalent G J H (.mul (.mul a b) c) (.mul a (.mul b c)) := fun _ => rfl
theorem mul_comm (a b : Word) : Equivalent G J H (.mul a b) (.mul b a) := act_commute G J H a b
theorem one_mul (a : Word) : Equivalent G J H (.mul .one a) a := fun _ => rfl
theorem mul_one (a : Word) : Equivalent G J H (.mul a .one) a := fun _ => rfl
theorem zero_mul (a : Word) : Equivalent G J H (.mul .zero a) .zero := fun _ => rfl
theorem mul_zero (a : Word) : Equivalent G J H (.mul a .zero) .zero := fun _ => act_zero G J H a
theorem mul_add (a b c : Word) : Equivalent G J H (.mul a (.add b c)) (.add (.mul a b) (.mul a c)) :=
  fun _ => act_additive G J H a _ _
theorem add_mul (a b c : Word) : Equivalent G J H (.mul (.add a b) c) (.add (.mul a c) (.mul b c)) :=
  fun _ => rfl

theorem imag_square : Equivalent G J H (.mul .imag .imag) (.neg .one) := J.square

theorem imag_inverse : Equivalent G J H (.mul .imag (.neg .imag)) .one := by
  intro x
  exact (G.additive_neg J.additive (J.act x)).trans
    ((congrArg G.neg (J.square x)).trans (G.neg_neg x))

theorem exists_square_neg_one : ∃ a : Word, Equivalent G J H (.mul a a) (.neg .one) :=
  ⟨.imag, imag_square G J H⟩

theorem zero_ne_one (w : Point) (hw : w ≠ G.zero) : ¬ Equivalent G J H .zero .one := by
  intro h
  exact hw (h w).symm

theorem imag_ne_zero (w : Point) (hw : w ≠ G.zero) : ¬ Equivalent G J H .imag .zero := by
  intro h
  have hn : G.neg w = G.zero := (J.square w).symm.trans ((congrArg J.act (h w)).trans (G.additive_zero J.additive))
  have hz := congrArg G.neg hn
  exact hw ((G.neg_neg w).symm.trans (hz.trans G.neg_zero))

/-- Nontriviality alone need not separate i from 1 in characteristic two. -/
theorem imag_ne_one (w : Point) (hw : w ≠ G.neg w) : ¬ Equivalent G J H .imag .one := by
  intro h
  exact hw ((h w).symm.trans ((congrArg J.act (h w)).symm.trans (J.square w)))


theorem two_mul_half : Equivalent G J H (.mul (.add .one .one) .half) .one := H.doubles

theorem half_mul_two : Equivalent G J H (.mul .half (.add .one .one)) .one := by
  intro x
  exact (H.additive x x).trans (H.doubles x)

def embed : ScalarWord → Word
  | .zero => .zero
  | .one => .one
  | .imag => .imag
  | .neg a => .neg (embed a)
  | .add a b => .add (embed a) (embed b)
  | .mul a b => .mul (embed a) (embed b)

theorem embed_action (a : ScalarWord) (x : Point) :
    act G J H (embed a) x = ScalarWord.act G J a x := by
  induction a generalizing x with
  | zero => rfl
  | one => rfl
  | imag => rfl
  | neg a ih => exact congrArg G.neg (ih x)
  | add a b ha hb => exact congrArgTwo G.add (ha x) (hb x)
  | mul a b ha hb => exact (ha _).trans (congrArg (ScalarWord.act G J a) (hb x))

theorem embed_respects {a b : ScalarWord} (h : ScalarWord.Equivalent G J a b) :
    Equivalent G J H (embed a) (embed b) :=
  fun x => (embed_action G J H a x).trans ((h x).trans (embed_action G J H b x).symm)

theorem embed_reflects {a b : ScalarWord} (h : Equivalent G J H (embed a) (embed b)) :
    ScalarWord.Equivalent G J a b :=
  fun x => (embed_action G J H a x).symm.trans ((h x).trans (embed_action G J H b x))

end Word
end Concise.NativeJointIncidenceOperatorCore
