import NativeCheckerSteps
import NativeCheckerLookup
import NativeCheckerSignals

/-! Script-by-script equivalence. Successful point scripts determine
numbered scripts even for tables that have no number coding. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.PointCheck
open NativeIncidencePlane (Origin Radial Plus Numeral Both EitherBit)
open NativeClosureProof (Table Rule Question Proof)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z : X}

open LocalCheck (check)
open NativeClosureProof (Entails)
variable {U : Program X} {us vs ks : List X} {T : Table} {xs ys p : List Nat}

theorem keys (a : Accept Q e f U us vs ks) : ∃ p, Coded Q e f p ks := by
  induction ks generalizing us with
  | nil => exact ⟨[],.nil⟩
  | cons k ks ih =>
    obtain ⟨_,key,_,rest⟩ := next_test.mp a
    obtain ⟨n,g⟩ := locate_numeral key
    obtain ⟨p,b⟩ := ih rest
    exact ⟨n::p,.cons g b⟩

variable (h : Three Q e f i)
include h

theorem unique_code (a : Coded Q e f xs us) (b : Coded Q e f ys us) : xs=ys := by
  unfold Coded at *
  induction a generalizing ys with
  | nil => cases b; rfl
  | cons ha _ ih =>
    cases b with
    | cons hb rest =>
      obtain rfl := (numeral_iff h ha hb).mp rfl
      obtain rfl := ih rest
      rfl

theorem accepts_iff (enc : Encoded Q e f T U) (a : Coded Q e f xs us)
    (b : Coded Q e f ys vs) (c : Coded Q e f p ks) :
    Accept Q e f U us vs ks ↔ check T (xs,ys) p=true := by
  unfold Coded at c
  induction c generalizing xs us with
  | nil => exact final_test.trans (covers_iff h a b)
  | cons key _ ih =>
    apply next_test.trans
    refine Iff.trans ?_ numbered_step.symm
    constructor
    · rintro ⟨s,look,ready,success⟩
      obtain ⟨r,tab,line⟩ := (locate_iff h enc key).mp look
      exact ⟨r,tab,(covers_iff h a line.1).mp ready,
        (ih (.cons line.2 a)).mp success⟩
    · rintro ⟨r,tab,ready,success⟩
      obtain ⟨s,line⟩ := code_line h r
      exact ⟨s,(locate_iff h enc key).mpr ⟨r,tab,line⟩,
        (covers_iff h a line.1).mpr ready,(ih (.cons line.2 a)).mpr success⟩

/-- Arbitrary point scripts are allowed on the left, with no promise
that their addresses represent natural numbers. -/
theorem exact_replay (enc : Encoded Q e f T U) (a : Coded Q e f xs us)
    (b : Coded Q e f ys vs) :
    (∃ ks, Accept Q e f U us vs ks) ↔ ∃ p, check T (xs,ys) p=true := by
  constructor
  · rintro ⟨ks,success⟩
    obtain ⟨p,g⟩ := keys success
    exact ⟨p,(accepts_iff h enc a b g).mp success⟩
  · rintro ⟨p,ok⟩
    obtain ⟨ks,g⟩ := code h p
    exact ⟨ks,(accepts_iff h enc a b g).mpr ok⟩

theorem complete (enc : Encoded Q e f T U) (a : Coded Q e f xs us) (b : Coded Q e f ys vs) :
    (∃ ks, Accept Q e f U us vs ks) ↔ Entails T (xs,ys) :=
  (exact_replay h enc a b).trans (ReplayRules.check_iff T _)

theorem on_points (enc : Encoded Q e f T U) (a : Coded Q e f xs us) (b : Coded Q e f ys vs) :
    (∃ ks, Accept Q e f U us vs ks) ↔ Forced Q e f (Formula.consequence T (xs,ys)) :=
  (exact_replay h enc a b).trans (h.forced_check T _).symm

#print axioms keys
#print axioms unique_code
#print axioms accepts_iff
#print axioms exact_replay
#print axioms complete
#print axioms on_points
end Concise.NativeIncidenceDiagram.LocalBook.PointCheck
