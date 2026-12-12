import NativeReplayHistory

/-! Omitting address 3 admits two different one-step proofs. Both are
shortest possible, and either one gives the same readouts at every time.
Fixing the generated proof numbers in Records is essential to uniqueness
of the extended states. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
namespace Concise.NativeIncidenceDiagram.Journal
open NativeClosureProof
open Replay (Slots Stored project store record)

def missingThree : Task := .inr ⟨3,by decide⟩
def changed : Slots Task := some (missingThree,true)

def alternative : Task → Proof
  | .inl s => answer (.inl s)
  | .inr a => if a.val=3 then [35] else answer (.inr a)

def alternativeCodes := record rules query alternative

/-- Rule 3 uses the chart, while rule 35 uses the code comparison
and the point tests. The table and the starting list are identical. -/
theorem one_step_pair :
    rules[3]?=some ([14],3) ∧ rules[35]?=some ([32,33],3) ∧
    answer missingThree=[3] ∧ alternative missingThree=[35] ∧
    complete rules (query missingThree) [3]=true ∧
    complete rules (query missingThree) [35]=true ∧
    complete rules (query missingThree) []=false := by decide

theorem alternative_accepted (t : Task) : complete rules (query t) (alternative t)=true := by
  cases t with
  | inl s => exact accepted (.inl s)
  | inr a =>
    by_cases he : a.val=3
    · have ha : a=⟨3,by decide⟩ := Fin.ext he
      subst a
      exact one_step_pair.2.2.2.2.2.1
    · rw [alternative,if_neg he]
      exact accepted _

theorem changed_code : codes changed≠alternativeCodes changed := by
  intro he
  have h : answer missingThree=alternative missingThree := proof_injective he
  rw [one_step_pair.2.2.1,one_step_pair.2.2.2.1] at h
  exact (by decide : ([3] : Proof)≠[35]) h

theorem code_eq_iff (z : Slots Task) : codes z=alternativeCodes z ↔ z≠changed := by
  refine ⟨fun h he => changed_code (he ▸ h),?_⟩
  intro hn
  rcases z with _|⟨t,_|_⟩
  · rfl
  · rfl
  · cases t with
    | inl => rfl
    | inr a =>
      have he : a.val≠3 := by
        intro ha
        have eq : a=⟨3,by decide⟩ := Fin.ext ha
        subst a
        exact hn rfl
      change encodeProof (answer (.inr a))=encodeProof (alternative (.inr a))
      rw [alternative,if_neg he]

variable {X I : Type} {k j : X → X → X} {cells : I → X → X} {d : Description X}
  {p : Nat → PointState X (Book.Bank I)} {q r : Nat → PointState X (JointBank I)}

/-- The only differing register is the proof slot. Even if the point
argument varies, every reading in that slot distinguishes the two runs. -/
theorem cell_eq_iff
    (hq : Stored k j (p 0).cell d.relation d.report d.firstSign d.nextSign codes q)
    (hr : Stored k j (p 0).cell d.relation d.report d.firstSign d.nextSign alternativeCodes r)
    (n : Nat) (z : Slots Task) (x y : X) :
    (q n).cell (.inr z) x=(r n).cell (.inr z) y ↔ z≠changed := by
  have heq := hq.projects hr.original n
  have ha : (q n).e=(r n).e := congrArg (fun a : PointState X (Book.Bank I) => a.e) heq
  have hb : (q n).f=(r n).f := congrArg (fun a : PointState X (Book.Bank I) => a.f) heq
  obtain ⟨l⟩ := (compatible_iff _).mp hq.1.compatible
  obtain ⟨_,_,hs⟩ := hq.1.2.2.2.2.2 n
  obtain ⟨C,he,hf⟩ := chart_of_frame l hs.1
  have hu := hq.reads n z x
  have hv := hr.reads n z y
  rw [← he,← hf] at hu
  rw [← ha,← hb,← he,← hf] at hv
  refine Iff.trans ?_ (code_eq_iff z)
  constructor
  · intro h
    rw [h] at hu
    exact Replay.numeral_separates C hu hv
  · intro h
    rw [h] at hu
    exact ((C.numeral _ _).mp hu).trans ((C.numeral _ _).mp hv).symm

theorem alternatives (hp : Solves k j cells d p) :
    ∃ q r : Nat → PointState X (JointBank I), Records k j cells d q ∧
      Stored k j (p 0).cell d.relation d.report d.firstSign d.nextSign alternativeCodes r ∧
      ∀ n, project (q n)=p n ∧ project (r n)=p n ∧
        Filed d.relation (q n) ∧ Filed d.relation (r n) ∧
        Carries d.relation (q n) ∧ Carries d.relation (r n) ∧
        q n≠r n ∧
        (∀ z x y, (q n).cell (.inr z) x=(r n).cell (.inr z) y ↔ z≠changed) ∧
        ∀ s w, Step d.relation s (q n) w (q (n+1)) ↔ Step d.relation s (r n) w (r (n+1)) := by
  obtain ⟨q,hq,hproj⟩ := extend hp
  have hs := hq.2
  rw [hproj 0] at hs
  obtain ⟨r,hr,_,_⟩ := store hp.runs alternativeCodes
  obtain ⟨l⟩ := (compatible_iff _).mp hr.1.compatible
  refine ⟨q,r,hq,hr,fun n => ?_⟩
  have hfile : Filed d.relation (r n) := Replay.Stored.checked hr alternative_accepted n
  obtain ⟨_,_,hf⟩ := hr.1.2.2.2.2.2 n
  have he := cell_eq_iff (d:=d) (p:=p) hs hr n
  refine ⟨hproj n,hr.projects hp.runs n,Replay.Stored.checked hs accepted n,hfile,
    hq.carries n,hfile.carries l hf.1,?_,he,fun s w =>
      (hs.step_iff hp.runs n s w).trans (hr.step_iff hp.runs n s w).symm⟩
  intro eq
  exact (he changed (p n).e (p n).e).mp (congrArg (fun a => a.cell (.inr changed) (p n).e) eq) rfl

#print axioms one_step_pair
#print axioms alternative_accepted
#print axioms changed_code
#print axioms code_eq_iff
#print axioms cell_eq_iff
#print axioms alternatives
end Concise.NativeIncidenceDiagram.Journal
