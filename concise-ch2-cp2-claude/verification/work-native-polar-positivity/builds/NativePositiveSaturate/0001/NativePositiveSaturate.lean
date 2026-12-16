import NativePositiveGate

/-! Decide the consequences of any finite list of single-output
rules. Saturate the tail, fire the first rule if enabled, then
saturate the tail once more. Once the head has fired, all later
states contain its conclusion. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Rule Table Question Proof Holds Models Interpretation Entails)
open LocalCheck (run fetch check present includes fetch_mem mem_fetch includes_iff present_iff)
variable {T : Table} {V : Interpretation} {xs ys zs : List Nat} {p q : Proof}

namespace ReplayRules

def Truth (v : Nat → Bool) : Interpretation := fun n => v n=true

theorem concatenate (left : run T xs p=some ys) (right : run T ys q=some zs) :
    run T xs (p ++ q)=some zs := by
  induction p generalizing xs with
  | nil =>
    have eq := Option.some.inj (show some xs=some ys from left)
    exact eq.symm ▸ right
  | cons n p ih =>
    change run T xs (n :: (p ++ q))=some zs
    rw [run] at left ⊢
    cases tab : fetch T n with
    | none => rw [tab] at left; cases left
    | some r =>
      rw [tab] at left ⊢
      change (if includes xs r.1 then run T (r.2::xs) p else none)=some ys at left
      change (if includes xs r.1 then run T (r.2::xs) (p ++ q) else none)=some zs
      cases ok : includes xs r.1 with
      | false => rw [ok] at left; cases left
      | true =>
        rw [ok] at left ⊢
        exact ih left

theorem saturate (T R : Table) (under : ∀ r, r ∈ R → r ∈ T) (xs : List Nat) :
    ∃ p ys, run T xs p=some ys ∧ Holds (fun n => n ∈ ys) xs ∧
      Models (fun n => n ∈ ys) R := by
  induction R generalizing xs with
  | nil => exact ⟨[],xs,rfl,fun _ a => a,fun _ h => nomatch h⟩
  | cons r rs ih =>
    have tail := ih (fun _ h => under _ (.tail _ h))
    obtain ⟨p,ys,hp,ext,models⟩ := tail xs
    cases enabled : includes ys r.1 with
    | false =>
      refine ⟨p,ys,hp,ext,fun a ha => ?_⟩
      cases ha with
      | head =>
        intro ready
        exact False.elim (Bool.noConfusion (enabled.symm.trans
          (includes_iff.mpr (fun _ hm => ready _ hm))))
      | tail _ h => exact models _ h
    | true =>
      obtain ⟨k,hk⟩ := mem_fetch (under _ (.head _))
      obtain ⟨q,zs,hq,more,sound⟩ := tail (r.2::ys)
      have step : run T ys (k::q)=some zs := by
        rw [run,hk]
        change (if includes ys r.1 then run T (r.2::ys) q else none)=some zs
        rw [enabled]
        exact hq
      refine ⟨_,zs,concatenate hp step,fun _ h => more _ (.tail _ (ext _ h)),fun a ha => ?_⟩
      cases ha with
      | head => exact fun _ => more _ (.head _)
      | tail _ h => exact sound _ h

theorem proof_or_failure (T : Table) (w : Question) :
    (∃ p, check T w p=true) ∨
    ∃ v, Models (Truth v) T ∧ Holds (Truth v) w.1 ∧ ¬ Holds (Truth v) w.2 := by
  obtain ⟨p,ys,hp,ext,sound⟩ := saturate T T (fun _ h => h) w.1
  cases ok : includes ys w.2 with
  | true =>
    left
    refine ⟨p,?_⟩
    unfold check
    rw [hp]
    exact ok
  | false =>
    right
    refine ⟨fun n => present n ys,fun r hr h => ?_,fun _ h => present_iff.mpr (ext _ h),?_⟩
    · exact present_iff.mpr (sound r hr (fun _ hn => present_iff.mp (h _ hn)))
    · intro h
      exact Bool.noConfusion (ok.symm.trans
        (includes_iff.mpr (fun _ hm => present_iff.mp (h _ hm))))

/-- Reconstruct validity from the lookup, inclusion and state transitions,
without invoking the earlier soundness theorem for the checker. -/
theorem carry (m : Models V T) (h : Holds V xs) (success : run T xs p=some ys) :
    Holds V ys := by
  induction p generalizing xs with
  | nil =>
    have eq := Option.some.inj (show some xs=some ys from success)
    exact eq ▸ h
  | cons n p ih =>
    rw [run] at success
    cases t : fetch T n with
    | none => rw [t] at success; cases success
    | some r =>
      rw [t] at success
      change (if includes xs r.1 then run T (r.2::xs) p else none)=some ys at success
      cases g : includes xs r.1 with
      | false => rw [g] at success; cases success
      | true =>
        rw [g] at success
        have last := m r (fetch_mem t) (fun j hj => h j (includes_iff.mp g j hj))
        refine ih (xs:=r.2::xs) ?_ success
        intro j hj
        cases hj with
        | head => exact last
        | tail _ ht => exact h _ ht

theorem valid {w : Question} (hp : check T w p=true) : Entails T w := by
  intro u m h
  unfold check at hp
  cases r : run T w.1 p with
  | none => rw [r] at hp; exact False.elim (Bool.noConfusion hp)
  | some l =>
    rw [r] at hp
    exact fun j hj => carry m h r j (includes_iff.mp hp j hj)

theorem check_iff (T : Table) (w : Question) :
    (∃ p, check T w p=true) ↔ Entails T w := by
  refine ⟨fun ⟨_,hp⟩ => valid hp,fun h => ?_⟩
  rcases proof_or_failure T w with result | ⟨v,m,g,bad⟩
  · exact result
  · exact False.elim (bad (h _ m g))

#print axioms concatenate
#print axioms saturate
#print axioms proof_or_failure
#print axioms valid
#print axioms check_iff
end ReplayRules
end Concise.NativeIncidenceDiagram.LocalBook
