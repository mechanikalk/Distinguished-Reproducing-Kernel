import NativeJointBooleanCheckerSoundness

/-! Kernel checks exercise all 22 logical constructors, exact context/binder
rejections, and agreement with the unchanged derivation-producing checker on
these explicit examples. The final theorem preserves the empty-index boundary. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointBooleanCheckerChecks
open NativeJointSyntax NativeJointTypedMeaning NativeJointExtensible

def infer : RuleInference Bool := fun _ _ code => if code then none else some .truth
abbrev P := Proof Bool

def examples : List (String × P × Formula × Bool) := [
  ("hyp", .impIntro (.hyp 0), .imp .truth .truth, true),
  ("truth", .truth, .truth, true),
  ("absurd", .impIntro (.absurd (.hyp 0)), .imp .falsity .truth, true),
  ("conjIntro", .conjIntro .truth .truth, .conj .truth .truth, true),
  ("conjLeft", .conjLeft .truth (.conjIntro .truth .truth), .truth, true),
  ("conjRight", .conjRight .truth (.conjIntro .truth .truth), .truth, true),
  ("impIntro", .impIntro .truth, .imp .truth .truth, true),
  ("impElim", .impElim .truth (.impIntro (.hyp 0)) .truth, .truth, true),
  ("allIntro", .allIntro .truth, .all .scalar .truth, true),
  ("allElim", .allElim .scalar (.eq (.bound 0) (.bound 0)) .zero (.allIntro .eqRefl), .eq .zero .zero, true),
  ("exIntro", .exIntro .zero .eqRefl, .ex .scalar (.eq (.bound 0) (.bound 0)), true),
  ("exElim", .exElim .scalar .truth (.exIntro .zero .truth) .truth, .truth, true),
  ("eqRefl", .eqRefl, .eq .zero .zero, true),
  ("eqSymm", .eqSymm .eqRefl, .eq .zero .zero, true),
  ("eqTrans", .eqTrans .zero .eqRefl .eqRefl, .eq .zero .zero, true),
  ("eqSubst", .eqSubst .scalar (.eq (.bound 0) .zero) .zero .zero .eqRefl .eqRefl, .eq .zero .zero, true),
  ("beta", .beta, .eq (.app (.lam .scalar (.lam .scalar (.bound 1))) .zero) (.lam .scalar .zero), true),
  ("fstPair", .fstPair, .eq (.fst (.pair .zero .one)) .zero, true),
  ("sndPair", .sndPair, .eq (.snd (.pair .zero .one)) .one, true),
  ("prodExt", .prodExt .eqRefl .eqRefl, .eq (.pair .zero .one) (.pair .zero .one), true),
  ("funExt", .funExt .eqRefl, .eq (.lam .scalar (.bound 0)) (.lam .scalar (.bound 0)), true),
  ("rule", .rule false, .truth, true),
  ("unequal reflexivity", .eqRefl, .eq .zero .one, false),
  ("unavailable hypothesis", .hyp 0, .truth, false),
  ("out-of-scope witness", .allIntro (.exIntro (.bound 1) .eqRefl), .all .scalar (.ex .scalar (.eq (.bound 0) (.bound 1))), false),
  ("fresh universal", .allIntro (.impIntro (.allIntro (.hyp 0))), .all .scalar (.imp (.eq (.bound 0) .zero) (.all .scalar (.eq (.bound 1) .zero))), true),
  ("captured hypothesis", .allIntro (.impIntro (.allIntro (.hyp 0))), .all .scalar (.imp (.eq (.bound 0) .zero) (.all .scalar (.eq (.bound 0) .zero))), false),
  ("escaping existential", .impIntro (.exElim .scalar (.eq (.bound 0) .zero) (.hyp 0) (.allIntro (.hyp 0))), .imp (.ex .scalar (.eq (.bound 0) .zero)) (.all .scalar (.eq (.bound 0) .zero)), false),
  ("captured beta", .beta, .eq (.app (.lam .scalar (.lam .scalar (.bound 1))) .zero) (.lam .scalar (.bound 0)), false),
  ("wrong rule conclusion", .rule false, .falsity, false),
  ("failed rule inference", .rule true, .truth, false),
  ("wrong universal argument type", .allElim .scalar (.eq (.bound 0) (.bound 0)) (.boolean true) (.allIntro .eqRefl), .eq .zero .zero, false),
  ("wrong existential witness type", .exIntro (.boolean true) .eqRefl, .ex .scalar (.eq (.bound 0) (.bound 0)), false),
  ("wrong transitive middle type", .eqTrans (.boolean false) .eqRefl .eqRefl, .eq .zero .zero, false),
  ("wrong equality substitution", .eqSubst .scalar (.eq (.bound 0) .zero) .zero .zero .eqRefl .eqRefl, .eq .one .zero, false),
  ("ill-typed goal", .eqRefl, .eq .zero (.boolean false), false)]

def agrees (e : String × P × Formula × Bool) : Bool :=
  (NativeJointBooleanChecker.check infer e.2.1 e.2.2.1 == e.2.2.2) &&
    (NativeJointExtensible.check infer e.2.1 e.2.2.1 == e.2.2.2)

theorem all_examples : examples.all agrees = true := by decide

def trivialOps : ScalarOps Unit where
  zero := (); one := (); neg := fun _ => (); add := fun _ _ => ()
  mul := fun _ _ => (); inv := fun _ => (); star := fun _ => ()

theorem infer_sound : RuleSound (Index := Index) trivialOps infer := by
  intro Γ Δ code p hi ρ h
  cases code <;> simp only [infer, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_true] at hi
  cases hi
  trivial

theorem no_closed_index_witness (proof : P) :
    NativeJointBooleanChecker.check infer proof (.ex .index .truth) = false := by
  cases h : NativeJointBooleanChecker.check infer proof (.ex .index .truth) with
  | false => rfl
  | true =>
    have hh := NativeJointBooleanChecker.check_sound (Index := PEmpty) trivialOps infer_sound
      proof (.ex .index .truth) h
    rcases hh with ⟨p,hp,ht⟩
    change some (NativeJointElaboration.TypedFormula.ex .index .truth) = some p at hp
    cases hp
    obtain ⟨x,_⟩ := ht
    exact PEmpty.elim x

end Concise.NativeJointBooleanCheckerChecks
