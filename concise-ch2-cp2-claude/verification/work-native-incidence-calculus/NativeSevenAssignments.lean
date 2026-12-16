import NativeGeometricFixedClaims

/-! Classify the unseeded Boolean fixed points. The three bits at matching,
movedUnit and balancedPair determine all thirty entries. Only the pattern
(false, true, false) fails to extend to a fixed assignment. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace Concise.NativeIncidenceClaims
open NativeGateUpdate NativeClosureProof

private def snapshot (b : Nat → Bool) := (List.range 30).map b

def pattern (a w c : Bool) : List Bool :=
  [a, a && w && c, a, a && w && c, a && w && c, a && w && c,
      w, c, w, c, c, w,
      w && c, a, a || w, (a || w) && c, w && c, a,
      a || w, w, a || w, a || w, a, a,
      a, w && c, a && w && c, w && c, a || w, a]

private theorem cons_iff (x y : Bool) (xs ys : List Bool) :
    x::xs=y::ys ↔ (x=true ↔ y=true) ∧ xs=ys := by
  rw [List.cons.injEq,← Bool.eq_iff_iff]

private theorem determined (b : Nat → Bool) (hb : update theory [] b=b) :
    (b 6=true → b 0=true ∨ b 9=true) ∧ snapshot b=pattern (b 0) (b 6) (b 9) := by
  have hv (b : Nat → Bool) : snapshot b =
    [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, b 9,
      b 10, b 11, b 12, b 13, b 14, b 15, b 16, b 17, b 18, b 19,
      b 20, b 21, b 22, b 23, b 24, b 25, b 26, b 27, b 28, b 29] := rfl
  have he := congrArg snapshot hb
  rw [hv,hv] at he
  rw [hv]
  simp +decide only [update,theory,markRules,rankRules,returnRules,converseRules,
    List.cons_append,List.nil_append,List.any_cons,List.any_nil,List.all_cons,List.all_nil] at he
  simp only [pattern,cons_iff,Bool.and_true,Bool.or_false,Bool.and_eq_true,Bool.or_eq_true] at he ⊢
  grind (splits := 50) only

private def unpack (xs : List Bool) (i : Nat) := xs[i]?.getD false

private theorem update_outside (b : Nat → Bool) :
    unpack (snapshot (update theory [] b)) = update theory [] b := by
  have heads : theory.all (fun r => decide (r.2 < 30)) = true := by decide
  funext i
  unfold unpack snapshot
  rw [List.getElem?_map]
  by_cases hi : i < 30
  · rw [List.getElem?_range hi]
    rfl
  rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]
  apply Bool.eq_iff_iff.mpr
  rw [update_true_iff]
  constructor
  · intro h
    contradiction
  · rintro (h|⟨r,hr,rfl,_⟩)
    · contradiction
    · exact False.elim (hi (of_decide_eq_true (List.all_eq_true.mp heads r hr)))

private def choices : List (List Bool) := [
  pattern false false false, pattern false false true, pattern false true true,
  pattern true false false, pattern true false true, pattern true true false,
  pattern true true true]

def seven : List (Nat → Bool) := choices.map unpack

private theorem classified (b : Nat → Bool) : update theory [] b=b ↔ b ∈ seven := by
  constructor
  · intro hb
    obtain ⟨h,he⟩ := determined b hb
    have hc (a w c : Bool) (hw : w=true → a=true ∨ c=true) : pattern a w c ∈ choices := by
      cases a <;> cases w <;> cases c <;> first | decide | contradiction | grind only
    have hr := update_outside b
    rw [hb,he] at hr
    exact List.mem_map.mpr ⟨_,hc _ _ _ h,hr⟩
  · intro h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    have test : choices.all (fun v => decide (snapshot (update theory [] (unpack v))=v))=true :=
      by decide
    have hr := update_outside (unpack w)
    rw [of_decide_eq_true (List.all_eq_true.mp test w hw)] at hr
    exact hr.symm

theorem exactly_seven : seven.length=7 ∧ seven.Nodup ∧
    ∀ b, update theory [] b=b ↔ b ∈ seven := by
  refine ⟨rfl,?_,classified⟩
  have h : (seven.map snapshot).Nodup := by decide
  exact List.Pairwise.of_map snapshot (fun a b h e => h (congrArg snapshot e)) h

end Concise.NativeIncidenceClaims
