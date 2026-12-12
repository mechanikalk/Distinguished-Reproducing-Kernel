import NativeJointProofChecker

/-! Kernel-evaluated acceptance and rejection checks for binder capture,
unavailable hypotheses, unequal equalities, and exact beta substitution. -/
namespace Concise.NativeJointProofChecks
open NativeJointSyntax NativeJointProofChecker NativeJointTypedMeaning

theorem accepts_reflexivity : check (.allIntro .eqRefl)
    (.all .scalar (.eq (.bound 0) (.bound 0))) = true := by decide

theorem rejects_unequal_reflexivity : check .eqRefl (.eq .zero .one) = false := by decide

theorem rejects_unavailable_hypothesis : check (.hyp 0) .truth = false := by decide

theorem accepts_witness : check (.allIntro (.exIntro (.bound 0) .eqRefl))
    (.all .scalar (.ex .scalar (.eq (.bound 0) (.bound 1)))) = true := by decide

theorem rejects_out_of_scope_witness : check (.allIntro (.exIntro (.bound 1) .eqRefl))
    (.all .scalar (.ex .scalar (.eq (.bound 0) (.bound 1)))) = false := by decide

theorem accepts_fresh_universal : check (.allIntro (.impIntro (.allIntro (.hyp 0))))
    (.all .scalar (.imp (.eq (.bound 0) .zero)
      (.all .scalar (.eq (.bound 1) .zero)))) = true := by decide

theorem rejects_captured_hypothesis : check (.allIntro (.impIntro (.allIntro (.hyp 0))))
    (.all .scalar (.imp (.eq (.bound 0) .zero)
      (.all .scalar (.eq (.bound 0) .zero)))) = false := by decide

theorem rejects_escaping_existential :
    check (.impIntro (.exElim .scalar (.eq (.bound 0) .zero) (.hyp 0) (.allIntro (.hyp 0))))
      (.imp (.ex .scalar (.eq (.bound 0) .zero))
        (.all .scalar (.eq (.bound 0) .zero))) = false := by decide

theorem accepts_beta_under_binder : check .beta
    (.eq (.app (.lam .scalar (.lam .scalar (.bound 1))) .zero)
      (.lam .scalar .zero)) = true := by decide

theorem rejects_captured_beta : check .beta
    (.eq (.app (.lam .scalar (.lam .scalar (.bound 1))) .zero)
      (.lam .scalar (.bound 0))) = false := by decide

theorem accepts_function_extensionality : check (.funExt .eqRefl)
    (.eq (.lam .scalar (.bound 0)) (.lam .scalar (.bound 0))) = true := by decide

def trivialOps : ScalarOps Unit where
  zero := ()
  one := ()
  neg := fun _ => ()
  add := fun _ _ => ()
  mul := fun _ _ => ()
  inv := fun _ => ()
  star := fun _ => ()

/-- A sound checker cannot create an inhabitant of an unspecified index type. -/
theorem no_closed_index_witness (proof : Proof) :
    check proof (.ex .index .truth) = false := by
  cases h : check proof (.ex .index .truth) with
  | false => rfl
  | true =>
    have hh := check_sound (Index := PEmpty) trivialOps proof (.ex .index .truth) h
    rcases hh with ⟨p, hp, ht⟩
    change some (NativeJointElaboration.TypedFormula.ex .index .truth) = some p at hp
    cases hp
    obtain ⟨x, _⟩ := ht
    exact PEmpty.elim x

end Concise.NativeJointProofChecks
