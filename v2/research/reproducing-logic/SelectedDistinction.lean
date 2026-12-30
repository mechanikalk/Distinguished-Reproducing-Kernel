import Drk.Papers.Logicality.Symmetry
import Drk.Papers.Logicality.ReproductiveSatisfaction
import Drk.Papers.Logicality.NativeEquations
import Drk.Papers.Logicality.History
import Drk.Papers.NoFreeParameters.PhaseSectionCalculation

/-! A separate check on the specified construction. This file has stronger
    imports than Renewal.lean. Its conclusions do not concern arbitrary rules. -/
noncomputable section
namespace FirstDistinction

open Drk.Logicality Drk.FPL.PhaseSectionCalculation
variable (D : Datum)

/-- Reaching the same immediate state would force equality after four steps.
    This uses the concrete fourth return, beyond renewed admissibility. -/
theorem same_destination {a b t : D.State} (ha : D.Event a t) (hb : D.Event b t) :
    a = b := by
  have aa := (D.event_endpoints ha).1
  have bb := (D.event_endpoints hb).1
  have h : D.successor a = D.successor b :=
    (D.event_output_unique (D.successor_event aa) ha).trans
      (D.event_output_unique hb (D.successor_event bb))
  have eq : D.orbit 4 a = D.orbit 4 b := by
    change D.successor (D.successor (D.successor (D.successor a))) =
      D.successor (D.successor (D.successor (D.successor b)))
    rw [h]
  exact (D.four_returns aa).symm.trans (eq.trans (D.four_returns bb))

/-- Both signs are inputs for one fixed datum. Only the stored phase varies.
    Each event returns the same basis. The successor directions differ. -/
theorem opposite_phases (r : D.Index → ℂ) :
    let a : D.State := phaseAxisCandidate D.compact D.Index 1 r
    let b : D.State := phaseAxisCandidate D.compact D.Index (-1) r
    D.Admissible a ∧ D.Admissible b ∧
    D.Event a (D.successor a) ∧ D.Event b (D.successor b) ∧
    (D.successor a).direction = ![0, (-1 : ℂ)] ∧
    (D.successor b).direction = ![0, (1 : ℂ)] ∧
    a ≠ b ∧ ¬ ∃ y, D.Event a y ∧ D.Event b y := by
  intro a b
  have ha : D.Admissible a := (D.admissible_iff_drk a).mpr
    (phaseAxisCandidate_admitted D.compact D.Index 1 (by simp) r)
  have hb : D.Admissible b := (D.admissible_iff_drk b).mpr
    (phaseAxisCandidate_admitted D.compact D.Index (-1) (by simp) r)
  have ne : a ≠ b := by
    intro h
    have val : (1 : ℂ) = -1 := congrArg (fun s : D.State => s.phase) h
    norm_num at val
  refine ⟨ha,hb,D.successor_event ha,D.successor_event hb,?_,?_,ne,?_⟩
  · exact phaseAxisCandidate_successor_direction D.compact D.Index 1 r
  · simpa only [neg_neg] using phaseAxisCandidate_successor_direction D.compact D.Index (-1) r
  · rintro ⟨y,ay,by'⟩
    exact ne (same_destination D ay by')

/-- One good event, a different proposed basis for that very event, and
    an input whose internal basis has been replaced. Only the last input
    is rejected. No comparison of two different geometries is involved. -/
theorem output_and_admission (s : D.State) (hs : D.Admissible s) :
    let t := D.successor s
    let bad : D.State := {s with kernelIn := 0}
    D.Admissible t ∧ D.Output s (D.basis,t) ∧ ¬ D.Output s (0,t) ∧
    (∀ n, ¬ D.Admissible (D.orbit n bad)) := by
  intro t bad
  have ok := D.successor_event hs
  refine ⟨(D.event_endpoints ok).2,ok,D.distinct_basis_excludes_output s t 0
    D.basis_ne_zero.symm,?_⟩
  intro n hn
  have hk : (0 : Datum.Basis) = D.basis :=
    D.admitted_internal_basis ((D.orbit_admissible_iff bad n).mp hn)
  exact D.basis_ne_zero hk.symm

open Drk.Logicality.NativeEquations
open Drk.FPL.GlobalReturnSuccessor Drk.FPL.KernelJetCarrier

/-- A fixed native equation has opposite answers on two admitted states of
    ONE datum. The negative proof is external to the equational language. -/
theorem native_answers (compact : Bool) :
    let a := separatingState compact 0
    let b := separatingState compact 1
    let q : Sentence := (.var 0, .zero)
    (datum compact).Admissible a ∧ (datum compact).Admissible b ∧
      ¬ Holds a q ∧ Holds b q := by
  intro a b q
  refine ⟨separatingState_admissible compact 0,separatingState_admissible compact 1,?_,?_⟩
  · intro h
    change denote (separatingState compact 0) (.var 0) =
      denote (separatingState compact 0) .zero at h
    rw [denote_separatingState, denote_separatingState] at h
    have he := congrArg (fun f : sectionSpan compact => (f : Section) 0) h
    change coefficient (.var 0) 0 • ((originSection compact : Section) 0) =
      coefficient .zero 0 • ((originSection compact : Section) 0) at he
    simp [coefficient,originSection_apply] at he
  · change denote (separatingState compact 1) (.var 0) =
      denote (separatingState compact 1) .zero
    rw [denote_separatingState,denote_separatingState]
    simp [coefficient]

/-- The two whole orbits have disjoint answers, hence cannot intersect.
    This proof uses truth transport, without appealing to the four-step return. -/
theorem native_orbits_separated (compact : Bool) (m n : ℕ) :
    let C := datum compact
    let a := separatingState compact 0
    let b := separatingState compact 1
    let q : Sentence := (.var 0, .zero)
    ¬ Holds (C.orbit m a) q ∧ Holds (C.orbit n b) q ∧
      C.orbit m a ≠ C.orbit n b ∧
      ¬ C.Event (C.orbit m a) (C.orbit n b) ∧
      ¬ C.Event (C.orbit n b) (C.orbit m a) := by
  intro C a b q
  obtain ⟨ha,hb,no,yes⟩ := native_answers compact
  have p : ¬ Holds (C.orbit m a) q := fun h => no ((holds_orbit_iff a ha q m).mp h)
  have r : Holds (C.orbit n b) q := (holds_orbit_iff b hb q n).mpr yes
  have carry : ∀ u v, C.Event u v → (Holds u q ↔ Holds v q) := by
    intro u v huv
    have hu := (C.event_endpoints huv).1
    have eq := C.event_output_unique (C.successor_event hu) huv
    subst v
    exact (holds_successor_iff u hu q).symm
  refine ⟨p,r,?_,fun h => p ((carry _ _ h).mpr r),fun h => p ((carry _ _ h).mp r)⟩
  intro eq
  exact p (eq.symm ▸ r)

/-! ## Can a return recognize itself?
    Candidate iteration is total. An event is a much stronger assertion. -/
def eraseKernel (s : D.State) : D.State := {s with kernelIn := 0}

def recordAt (s : D.State) (n : ℕ) :=
  let u := D.orbit n s
  (u.phase, u.direction, u.content)

/-- The zero kernel stays zero. The update of the other fields does not
    consult it, even on a candidate outside the admitted domain. -/
theorem erase_orbit (s : D.State) (n : ℕ) :
    D.orbit n (eraseKernel D s) = eraseKernel D (D.orbit n s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Datum.orbit,Function.iterate_succ_apply'] at ih ⊢
    rw [ih]
    rfl

/-- Identical entire records, including literal four-step return of each
    full candidate, with opposite reproductive status at EVERY step. -/
theorem matched_cycles (s : D.State) (hs : D.Admissible s) :
    let b := eraseKernel D s
    D.orbit 4 s = s ∧ D.orbit 4 b = b ∧ recordAt D b = recordAt D s ∧
    ∀ n, D.Reproduces (D.orbit n s) ∧ ¬ D.Reproduces (D.orbit n b) := by
  intro b
  refine ⟨D.four_returns hs, (erase_orbit D s 4).trans
    (congrArg (eraseKernel D) (D.four_returns hs)), ?_, ?_⟩
  · funext n
    unfold recordAt b
    rw [erase_orbit]
    rfl
  · intro n
    exact ⟨(D.orbit_reproduces_iff s n).mpr ((D.admissible_iff_reproduces s).mp hs),
      fun h => (output_and_admission D s hs).2.2.2 n
        ((D.admissible_iff_reproduces _).mpr h)⟩

theorem no_record_reader :
    ¬ ∃ p : D.State → Prop, (∀ s t, recordAt D s = recordAt D t → (p s ↔ p t)) ∧
      ∀ s, p s ↔ D.Reproduces s := by
  obtain ⟨s,hs⟩ := D.nonempty
  obtain ⟨_,_,eq,diff⟩ := matched_cycles D s hs
  rintro ⟨p,stable,correct⟩
  exact (diff 0).2 ((correct _).mp ((stable _ _ eq).mpr ((correct _).mpr (diff 0).1)))

theorem full_test (s : D.State) :
    D.Reproduces s ↔ s.kernelIn = D.basis ∧ ValidFrame s :=
  (D.admissible_iff_reproduces s).symm.trans (D.admissible_iff s)

theorem equations_agree {compact : Bool} (s : (datum compact).State)
    (n : ℕ) (e : Sentence) :
    Holds ((datum compact).orbit n (eraseKernel (datum compact) s)) e ↔
    Holds ((datum compact).orbit n s) e := by
  rw [erase_orbit]
  simp only [Holds, denote_normal]
  rfl

open Drk.Logicality.NativeArithmetic

/-- Even varying the registers with the entire visible record cannot
    recover the hidden distinction. No restriction on the formula. -/
theorem no_prepared_test (compact : Bool) :
    let C := datum compact
    ¬ ∃ (ρ : C.State → ℕ → ℕ) (φ : NFormula),
      (∀ a b, recordAt C a = recordAt C b → ρ a = ρ b) ∧
      ∀ a, NativeFormula (prepareRegisters a (ρ a)) φ ↔ C.Reproduces a := by
  intro C
  rintro ⟨ρ, φ, respects, correct⟩
  apply no_record_reader C
  refine ⟨fun s => numberFormula (ρ s) φ, ?_, ?_⟩
  · intro a b h
    change numberFormula (ρ a) φ ↔ numberFormula (ρ b) φ
    rw [respects a b h]
  · intro s
    exact (nativeFormula_prepare s (ρ s) φ).symm.trans (correct s)

/-- Proposals with one variable field. No change to the selected law. -/
def phaseProposal (s : D.State) (n : ℕ) : D.State := {s with phase := (n : ℂ)}

theorem phase_criterion (s : D.State) (hs : D.Admissible s) (n : ℕ) :
    D.Reproduces (phaseProposal D s n) ↔ n = 1 := by
  have ok := (full_test D s).mp ((D.admissible_iff_reproduces s).mp hs)
  rw [full_test]
  change (s.kernelIn = D.basis ∧ ‖(n : ℂ)‖ = 1 ∧
    ∑ i, Complex.normSq (s.direction i) = 1) ↔ n = 1
  simp [ok.1,ok.2.2]

/-- A working carrier can speak about a different candidate. Supply its
    number n, not its status. The same two formulas cover every n. -/
theorem phase_report {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (n : ℕ) :
    let C := datum compact
    let t := prepareRegisters s (fun _ => n)
    let φ := NFormula.equal (.ref 0) (.lit 1)
    let q := phaseProposal C s n
    (executionDatum compact).Reproduces t ∧
    (ReproductiveFormulaHolds t φ ↔ C.Reproduces q) ∧
    (ReproductiveFormulaHolds t (.neg φ) ↔ ¬ C.Reproduces q) := by
  intro C t φ q
  refine ⟨((executionDatum compact).admissible_iff_reproduces _).mp
    ((prepareRegisters_admissible_iff s _).mpr hs), ?_, ?_⟩
  · exact (reproductiveFormulaHolds_prepare_iff s _ φ).trans
      ((and_iff_right hs).trans (phase_criterion C s hs n).symm)
  · exact (reproductiveFormulaHolds_prepare_iff s _ (.neg φ)).trans
      ((and_iff_right hs).trans (not_congr (phase_criterion C s hs n)).symm)

/-! ## Recovering applicability from successful data. These are external
    theorems about the selected construction. No new clause in Output. -/
def profile (s : D.State) : Datum.Basis × ℝ × ℝ :=
  (s.kernelIn, ‖s.phase‖, ∑ i, Complex.normSq (s.direction i))

theorem profile_iff (s : D.State) :
    profile D s = (D.basis, 1, 1) ↔ D.Admissible s := by
  rw [D.admissible_iff_reproduces, full_test]
  simp only [profile, Prod.mk.injEq, ValidFrame]

/-- For the given measurements and equality, any successful sample at any
    time specifies the whole class, even for queries outside its orbit. -/
theorem condition_from_return (s : D.State) (hs : D.Admissible s) (n : ℕ) (a : D.State) :
    (profile D a = profile D (D.orbit n s) ↔ D.Admissible a) ∧
    (D.Admissible a ↔ ∃ b, D.Event b a) ∧
    (D.Admissible a ↔ ∃ b, D.Event a b) := by
  rw [(profile_iff D _).mpr (D.orbit_admissible hs n)]
  exact ⟨profile_iff D a,D.admissible_iff_prior_event a,D.admissible_iff_reproduces a⟩

/-- A literal formula and its argument occupy different native sections. -/
def phaseTest : NFormula := .equal (.ref 0) (.lit 1)
def phaseData (n : ℕ) : ℕ → ℕ
  | 0 => n
  | _ + 1 => 1

def testPacket {compact : Bool} (s : (datum compact).State) (n : ℕ) :=
  formulaPacket s (phaseData n) phaseTest

/-- The stored formula expresses the condition on the entire restricted
    family, while carrier reproduction holds for every argument. -/
theorem stored_phase_condition {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) (n k : ℕ) :
    let C := datum compact
    let E := executionDatum compact
    let t := E.orbit k (testPacket s n)
    E.Reproduces t ∧ t = testPacket (C.orbit k s) n ∧
    t.content (.inr 0) = naturalSection compact (encodeNFormula phaseTest) ∧
    t.content (.inr 1) = naturalSection compact n ∧
    (ReproductiveStoredFormulaHolds t ↔ C.Reproduces (phaseProposal C s n)) := by
  intro C E t
  have ok : E.Admissible (testPacket s n) :=
    (formulaPacket_admissible_iff s _ _).mpr hs
  have step : t = testPacket (C.orbit k s) n := orbit_formulaPacket s _ _ k
  refine ⟨(E.admissible_iff_reproduces t).mp (E.orbit_admissible ok k),step,?_,?_,?_⟩
  · rw [step]
    rfl
  · rw [step]
    rfl
  · exact (reproductiveStoredFormulaHolds_orbit_iff _ k).trans
      ((reproductiveStoredFormulaHolds_packet_iff s (phaseData n) phaseTest).trans
        ((and_iff_right hs).trans (phase_criterion C s hs n).symm))

/-- Even changing the original source cannot make an iterate of the
    successful packet carry a rejected argument in this format. -/
theorem packet_orbit_only_one {compact : Bool} (s t : (datum compact).State) (k n : ℕ)
    (same : (executionDatum compact).orbit k (testPacket s 1) = testPacket t n) :
    n = 1 := by
  unfold testPacket at same
  rw [orbit_formulaPacket] at same
  have h := congrArg (fun u : (executionDatum compact).State => u.content (.inr 1)) same
  exact naturalSection_injective compact h.symm

def twiceArg {compact : Bool} (t : (executionDatum compact).State) :=
  writeArithmetic t 1 (.plus (.ref 1) (.ref 1))

theorem twice_packet {compact : Bool} (s : (datum compact).State) (n : ℕ) :
    twiceArg (testPacket s n) = testPacket s (n+n) := by
  unfold twiceArg testPacket formulaPacket
  rw [writeArithmetic_prepare]
  apply congrArg (prepareRegisters s)
  funext i
  match i with
  | 0 => simp [Function.update]
  | 1 => simp [Function.update, evalNumber, phaseData]
  | m + 2 => simp [Function.update, phaseData]

/-- The register write commutes with the reproductive successor. It is
    not a reproductive iterate. The report changes while both carriers work. -/
theorem extra_calculation {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) :
    let E := executionDatum compact
    let a := testPacket s 1
    let b := twiceArg a
    E.successor b = twiceArg (E.successor a) ∧
    E.Reproduces a ∧ E.Reproduces b ∧
    ReproductiveStoredFormulaHolds a ∧ ¬ ReproductiveStoredFormulaHolds b ∧
    ∀ k, E.orbit k a ≠ b := by
  intro E a b
  have h : b = testPacket s 2 := twice_packet s 1
  have one := stored_phase_condition s hs 1 0
  have two := stored_phase_condition s hs 2 0
  refine ⟨successor_writeArithmetic a 1 _,one.1,?_,
    one.2.2.2.2.mpr ((phase_criterion _ s hs 1).mpr rfl),?_,?_⟩
  · rw [h]
    exact two.1
  · rw [h]
    exact fun yes => absurd ((phase_criterion _ s hs 2).mp (two.2.2.2.2.mp yes)) (by decide)
  · exact fun k eq => absurd (packet_orbit_only_one s s k 2 (eq.trans h)) (by decide)

/-- Reusing entire fields, even arbitrary content, preserves admission. -/
theorem whole_fields (a b c d : D.State) (ha : D.Admissible a)
    (hb : D.Admissible b) (hc : D.Admissible c) :
    D.Admissible ⟨a.kernelIn, b.phase, c.direction, d.content⟩ :=
  (D.admissible_iff _).mpr ⟨D.admitted_internal_basis (s := a) ha,
    ((D.admissible_iff b).mp hb).2.1, ((D.admissible_iff c).mp hc).2.2⟩

def exchangeCoordinate (a b : D.State) : D.State :=
  {a with direction := ![a.direction 0,b.direction 1]}

/-- The actual axis input and its immediate output provide two failed
    combinations IF individual coordinates can be proposed independently. -/
theorem coordinate_cross (r : D.Index → ℂ) :
    let a : D.State := phaseAxisCandidate D.compact D.Index 1 r
    let b := D.successor a
    D.Event a b ∧ a.direction = ![1, 0] ∧ b.direction = ![0, -1] ∧
    ¬ D.Admissible (exchangeCoordinate D a b) ∧
    ¬ D.Admissible (exchangeCoordinate D b a) := by
  intro a b
  have ha : a.direction = ![1, 0] := rfl
  have hb : b.direction = ![0, -1] :=
    phaseAxisCandidate_successor_direction D.compact D.Index 1 r
  refine ⟨(opposite_phases D r).2.2.1,ha,hb,?_,?_⟩
  · intro h
    have bad := ((D.admissible_iff _).mp h).2.2
    norm_num [exchangeCoordinate,ha,hb,Fin.sum_univ_two] at bad
  · intro h
    have bad := ((D.admissible_iff _).mp h).2.2
    norm_num [exchangeCoordinate,ha,hb,Fin.sum_univ_two] at bad

open Matrix

/-- A single candidate unchanged by reversing both axes cannot
    supply an admitted direction. -/
theorem no_invariant_representative (s : D.State)
    (fixed : D.transport (-1) s = s) : ¬ D.Admissible s := by
  intro hs
  have ne := carried_direction_nonzero D.compact D.Index ((D.admissible_iff s).mp hs).2
  have h := congrArg (fun u : D.State => u.direction) fixed
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec s.direction = s.direction at h
  rw [neg_mulVec,one_mulVec] at h
  exact ne (neg_eq_self.mp h)

/-- The same coordinate change preserves the selected kernel. -/
def turnBasis (k : Datum.Basis) : Datum.Basis :=
  fun z w => k ((-1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose.mulVec z)
    ((-1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose.mulVec w)

theorem no_neutral_lift (lift : Datum.Basis → D.State)
    (natural : D.transport (-1) (lift D.basis) = lift (turnBasis D.basis)) :
    turnBasis D.basis = D.basis ∧ ¬ D.Admissible (lift D.basis) := by
  obtain ⟨s,hs⟩ := D.nonempty
  have unit : (-1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * (-1) = 1 := by
    rw [conjTranspose_neg, conjTranspose_one, neg_mul_neg, one_mul]
  have hk : turnBasis D.basis = D.basis :=
    (congrArg turnBasis (D.admitted_internal_basis hs).symm).trans
      (D.admitted_internal_basis (D.admissible_transport _ unit hs))
  exact ⟨hk,no_invariant_representative D _ (natural.trans (congrArg lift hk))⟩

def emptyFrame (k : Datum.Basis) : D.State := ⟨k,0,0,fun _ => 0⟩

/-- Example of a candidate-forming operation that respects the reversal.
    Interpreting the returned kernel this way is extra, not an event. -/
theorem empty_frame_example :
    (emptyFrame D D.basis).kernelIn = D.basis ∧
    ¬ D.Admissible (emptyFrame D D.basis) := by
  refine ⟨rfl,(no_neutral_lift D (emptyFrame D) ?_).2⟩
  unfold Datum.transport Drk.FPL.ActualSuccessorCovariance.transportState
  simp only [emptyFrame,mul_zero,mulVec_zero]
  rfl

/-- The actual local coding. This number has no invariant significance. -/
theorem phase_code : encodeNFormula phaseTest = 85 := by decide

def reuseCode {compact : Bool} (t : (executionDatum compact).State) :=
  writeArithmetic t 1 (.ref 0)

/-- Mere copying from the code position into the argument position,
    without adding two values, suffices in this particular encoding. -/
theorem copy_code {compact : Bool} (s : (datum compact).State) (n : ℕ) :
    reuseCode (testPacket s n) = testPacket s 85 := by
  unfold reuseCode testPacket formulaPacket
  rw [writeArithmetic_prepare]
  apply congrArg (prepareRegisters s)
  funext i
  match i with
  | 0 => simp [Function.update]
  | 1 => simp [Function.update, evalNumber, phaseData, phase_code]
  | m + 2 => simp [Function.update, phaseData]

theorem copied_case {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) :
    let E := executionDatum compact
    let a := testPacket s 1
    let b := reuseCode a
    E.successor b = reuseCode (E.successor a) ∧
    E.Reproduces b ∧ ¬ ReproductiveStoredFormulaHolds b ∧
    ¬ (datum compact).Reproduces (phaseProposal (datum compact) s 85) ∧
    ∀ k, E.orbit k a ≠ b := by
  intro E a b
  have h : b = testPacket s 85 := copy_code s 1
  have report := stored_phase_condition s hs 85 0
  have no : ¬ (datum compact).Reproduces (phaseProposal (datum compact) s 85) :=
    fun yes => absurd ((phase_criterion _ s hs 85).mp yes) (by decide)
  refine ⟨successor_writeArithmetic a 1 _,?_,?_,no,?_⟩
  · rw [h]
    exact report.1
  · rw [h]
    exact fun yes => no (report.2.2.2.2.mp yes)
  · exact fun k eq => absurd (packet_orbit_only_one s s k 85 (eq.trans h)) (by decide)

/-- Any injective numbering must assign a number other than 1 to at
    least one of these two presentations of the very same condition.
    This is independent of 85. It does not assert internal availability
    of either presentation, a recoding or a substitution operation. -/
theorem two_presentations (code : NFormula → ℕ) (inj : Function.Injective code) :
    ∃ φ, (∀ ρ, numberFormula ρ φ ↔ ρ 0 = 1) ∧ code φ ≠ 1 := by
  let ψ := NFormula.equal (.lit 1) (.ref 0)
  by_cases h : code phaseTest = 1
  · refine ⟨ψ,fun ρ => eq_comm,?_⟩
    intro same
    have e : ψ = phaseTest := inj (same.trans h.symm)
    exact absurd e (by decide : NFormula.equal (.lit 1) (.ref 0) ≠ phaseTest)
  · exact ⟨phaseTest,fun _ => Iff.rfl,h⟩

/-! ## Reusing a coordinate. Fixed-frame and frame-independent answers.
    These comparisons use the selected construction's unitary transports.
    An exchange forms a candidate. It need not be an event. -/

open Drk.FPL.CarriedAnchorFrame Drk.FPL.IntrinsicPhaseSuccessor

def share (s : D.State) : ℝ := Complex.normSq (s.direction 1)

theorem coordinate_sum {a : D.State} (ha : D.Admissible a) :
    Complex.normSq (a.direction 0) + share D a = 1 := by
  simpa only [Fin.sum_univ_two,share] using ((D.admissible_iff a).mp ha).2.2

/-- Only the original state has to be admitted. -/
theorem coordinate_iff {a : D.State} (ha : D.Admissible a) (b : D.State) :
    D.Admissible (exchangeCoordinate D a b) ↔ share D a = share D b := by
  have good := (D.admissible_iff a).mp ha
  have eq := coordinate_sum D ha
  have test : D.Admissible (exchangeCoordinate D a b) ↔
      Complex.normSq (a.direction 0) + share D b = 1 := by
    rw [D.admissible_iff]
    change (a.kernelIn = D.basis ∧ ‖a.phase‖ = 1 ∧
      ∑ i, Complex.normSq (![a.direction 0, b.direction 1] i) = 1) ↔ _
    simp only [and_iff_right (D.admitted_internal_basis ha), and_iff_right good.2.1,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, share]
  exact test.trans ⟨fun h => add_left_cancel (eq.trans h.symm),
    fun h => (congrArg (Complex.normSq (a.direction 0) + ·) h).symm.trans eq⟩

theorem share_after {a b : D.State} (e : D.Event a b) :
    share D b = 1 - share D a := by
  have ha := (D.event_endpoints e).1
  have h := (D.admissible_iff a).mp ha
  have dir : b.direction = -companion a.phase a.direction := by
    rw [D.event_output_unique e (D.successor_event ha)]
    exact own_direction h.2.2
  have mag : Complex.normSq a.phase = 1 := by
    rw [Complex.normSq_eq_norm_sq, h.2.1]
    norm_num
  calc
    share D b = Complex.normSq (a.direction 0) := by
      simp [share,dir,companion,map_mul,mag]
    _ = 1 - share D a := eq_sub_of_add_eq (coordinate_sum D ha)

theorem adjacent_exchange {a b : D.State} (e : D.Event a b) :
    D.Admissible (exchangeCoordinate D a b) ↔ share D a = 1/2 := by
  rw [coordinate_iff D (D.event_endpoints e).1,share_after D e]
  constructor <;> intro h <;> linarith

def axes (a : D.State) := frame a.phase a.direction

theorem axes_unitary {a : D.State} (ha : D.Admissible a) :
    (axes D a).conjTranspose * axes D a = 1 := by
  have h := (D.admissible_iff _).mp ha
  exact frame_unitary h.2.1 h.2.2

theorem frame_first (δ : ℂ) (v : Fin 2 → ℂ) :
    (frame δ v).mulVec ![1,0] = v := by
  funext i
  fin_cases i <;> simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem to_axis {a : D.State} (ha : D.Admissible a) :
    (axes D a).conjTranspose.mulVec a.direction = ![1,0] := by
  calc
    _ = (axes D a).conjTranspose.mulVec ((axes D a).mulVec ![1,0]) :=
      congrArg (axes D a).conjTranspose.mulVec (frame_first a.phase a.direction).symm
    _ = _ := by rw [mulVec_mulVec, axes_unitary D ha, one_mulVec]

/-- Display the complete state in a frame with any unit input direction. -/
theorem place_direction {a : D.State} (ha : D.Admissible a) (v : Fin 2 → ℂ)
    (hv : ∑ i, Complex.normSq (v i) = 1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U.conjTranspose * U = 1 ∧
      (D.transport U a).direction = v := by
  have h : (frame 1 v).conjTranspose * frame 1 v = 1 :=
    frame_unitary (by simp) hv
  refine ⟨frame 1 v * (axes D a).conjTranspose,?_,?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (frame 1 v).conjTranspose,h,one_mul]
    exact mul_eq_one_comm.mp (axes_unitary D ha)
  · change (frame 1 v * (axes D a).conjTranspose).mulVec a.direction = v
    rw [← mulVec_mulVec,to_axis D ha,frame_first]

/-- Two frames for EVERY actual step. Changing the frame and then using
    the second slot makes a different proposal from transforming a fixed
    proposal. The original successful event transports in both cases. -/
theorem two_frames {a b : D.State} (e : D.Event a b) :
    (∃ U : Matrix (Fin 2) (Fin 2) ℂ, U.conjTranspose * U = 1 ∧
      D.Event (D.transport U a) (D.transport U b) ∧
      ¬ D.Admissible (exchangeCoordinate D (D.transport U a) (D.transport U b))) ∧
    (∃ U : Matrix (Fin 2) (Fin 2) ℂ, U.conjTranspose * U = 1 ∧
      D.Event (D.transport U a) (D.transport U b) ∧
      D.Admissible (exchangeCoordinate D (D.transport U a) (D.transport U b))) := by
  have ha := (D.event_endpoints e).1
  constructor
  · obtain ⟨U,hU,hu⟩ := place_direction D ha ![1,0] (by simp [Fin.sum_univ_two])
    have e' := D.event_transport U hU e
    refine ⟨U,hU,e',?_⟩
    rw [adjacent_exchange D e']
    norm_num [share,hu]
  · let c : ℂ := ⟨1/2,1/2⟩
    have hc : Complex.normSq c = 1/2 := by norm_num [c,Complex.normSq_apply]
    obtain ⟨U,hU,hu⟩ := place_direction D ha ![c,c] (by norm_num [Fin.sum_univ_two,hc])
    have e' := D.event_transport U hU e
    refine ⟨U,hU,e', (adjacent_exchange D e').mpr ?_⟩
    simp [share,hu,hc]

def EveryFrame (a b : D.State) :=
  ∀ U : Matrix (Fin 2) (Fin 2) ℂ, U.conjTranspose * U = 1 →
    D.Admissible (exchangeCoordinate D (D.transport U a) (D.transport U b))

/-- Interchangeability in all frames is precisely equality of complex
    rays of the two unit directions. Phase fields and content need not agree. -/
theorem every_frame_iff_ray {a b : D.State} (ha : D.Admissible a) (hb : D.Admissible b) :
    EveryFrame D a b ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ b.direction = c • a.direction := by
  constructor
  · intro ok
    let U := (axes D a).conjTranspose
    have unit : U.conjTranspose * U = 1 := by
      unfold U
      rw [conjTranspose_conjTranspose]
      exact mul_eq_one_comm.mp (axes_unitary D ha)
    have good := D.admissible_transport U unit hb
    have eq := (coordinate_iff D (D.admissible_transport U unit ha) _).mp (ok U unit)
    have h0 : share D (D.transport U a) = 0 := by
      change Complex.normSq (((axes D a).conjTranspose.mulVec a.direction) 1) = 0
      simp [to_axis D ha]
    have z : share D (D.transport U b) = 0 := eq.symm.trans h0
    have zero : (D.transport U b).direction 1 = 0 := Complex.normSq_eq_zero.mp z
    let c := (D.transport U b).direction 0
    have hc : Complex.normSq c = 1 := by
      have t := coordinate_sum D good
      rw [z, add_zero] at t
      exact t
    have dir : U.mulVec b.direction = c • (![1,0] : Fin 2 → ℂ) := by
      change (D.transport U b).direction = _
      funext i
      fin_cases i <;> simp [c,zero]
    refine ⟨c,?_,?_⟩
    · rw [Complex.normSq_eq_norm_sq] at hc
      nlinarith [norm_nonneg c]
    · have h := congrArg (axes D a).mulVec dir
      rw [mulVec_mulVec, show axes D a * U = 1 from mul_eq_one_comm.mp
        (axes_unitary D ha),one_mulVec,mulVec_smul] at h
      exact h.trans (congrArg (c • ·) (frame_first a.phase a.direction))
  · rintro ⟨c,hc,e⟩ U hU
    have h : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq,hc]; norm_num
    apply (coordinate_iff D (D.admissible_transport U hU ha) _).mpr
    change Complex.normSq (U.mulVec a.direction 1) = Complex.normSq (U.mulVec b.direction 1)
    rw [e,mulVec_smul,Pi.smul_apply,smul_eq_mul,map_mul,h,one_mul]

theorem first_step_fails_some_frame {a b : D.State} (e : D.Event a b) :
    ¬ EveryFrame D a b := by
  obtain ⟨U,hU,_,no⟩ := (two_frames D e).1
  exact fun ok => no (ok U hU)

theorem no_diagonal_event (a : D.State) : ¬ D.Event a a := by
  intro h
  have ha := (D.event_endpoints h).1
  exact first_step_fails_some_frame D h
    ((every_frame_iff_ray D ha ha).mpr ⟨1,norm_one,(one_smul ℂ a.direction).symm⟩)

theorem second_step_passes {a b c : D.State} (ab : D.Event a b) (bc : D.Event b c) :
    EveryFrame D a c := by
  intro U hU
  have xy := D.event_transport U hU ab
  have yz := D.event_transport U hU bc
  rw [coordinate_iff D (D.event_endpoints xy).1,share_after D yz,share_after D xy]
  ring

/-- Projective recovery after two steps is strictly weaker than recovery
    of the direction vector. The latter has reversed sign. -/
theorem second_not_whole {a : D.State} (ha : D.Admissible a) :
    EveryFrame D a (D.orbit 2 a) ∧ (D.orbit 2 a).direction = -a.direction ∧
    D.orbit 2 a ≠ a ∧ D.orbit 4 a = a := by
  have hg := (D.admissible_iff a).mp ha
  have hf := own_sector D.compact D.Index hg
  have dir : (D.orbit 2 a).direction = -a.direction := by
    change (((gluedProposal D.compact D.Index).successor^[2]) a).direction = _
    rw [glued_orbit_eq_fixed D.compact D.Index a.phase a.direction hg.2.1 hg.2.2 hf]
    have eq := Drk.FPL.SuccessiveReturnEvaluation.actual_two_successors
      D.compact D.Index a.phase a.direction hf
    exact congrArg (fun u : D.State => u.direction) eq
  refine ⟨second_step_passes D (D.successor_event ha)
    (D.successor_event (D.orbit_admissible ha 1)),dir,?_,D.four_returns ha⟩
  intro h
  rw [h] at dir
  exact carried_direction_nonzero D.compact D.Index hg.2 (neg_eq_self.mp dir.symm)


/-! ## Two calculations and a single successor.
    Arithmetic programs preserve events. They are not alternatives
    to the reproductive successor. -/

def writeOneX : List Instruction := [(0,.lit 1)]
def writeOneY : List Instruction := [(1,.lit 1)]
def readXintoY : List Instruction := [(1,.ref 0)]

theorem native_preserves_options {compact : Bool} (program : List Instruction)
    (s u : (executionDatum compact).State) :
    (executionDatum compact).Event (runNative program s) u ↔
      ∃ t, (executionDatum compact).Event s t ∧ runNative program t = u := by
  let E := executionDatum compact
  constructor
  · intro e
    have hs := (runNative_admissible_iff s program).mp (E.event_endpoints e).1
    have st := E.successor_event hs
    exact ⟨_,st,E.event_output_unique (runNative_event s _ program st) e⟩
  · rintro ⟨t,st,rfl⟩
    exact runNative_event s t program st

/-- The two writes to fixed distinct registers commute on every state. -/
theorem constants_commute {compact : Bool} (s : (executionDatum compact).State) :
    runNative writeOneX (runNative writeOneY s) =
      runNative writeOneY (runNative writeOneX s) := by
  apply congrArg (fun c => State.mk s.kernelIn s.phase s.direction c)
  funext i
  cases i with
  | inl k => rfl
  | inr k =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | _+2 => rfl

theorem read_depends {compact : Bool} (s : (datum compact).State)
    (hs : (datum compact).Admissible s) :
    let E := executionDatum compact
    let a := prepareRegisters s (fun _ => 0)
    let b := runNative readXintoY (runNative writeOneX a)
    let c := runNative writeOneX (runNative readXintoY a)
    E.Admissible a ∧ E.Admissible b ∧ E.Admissible c ∧
      b.content (.inr 1) = naturalSection compact 1 ∧
      c.content (.inr 1) = naturalSection compact 0 ∧ b ≠ c := by
  intro E a b c
  have ha := (prepareRegisters_admissible_iff s (fun _ => 0)).mpr hs
  have hb : E.Admissible b := (runNative_admissible_iff _ _).mpr
    ((runNative_admissible_iff _ _).mpr ha)
  have hc : E.Admissible c := (runNative_admissible_iff _ _).mpr
    ((runNative_admissible_iff _ _).mpr ha)
  have one : b.content (.inr 1) = naturalSection compact 1 := by
    unfold b a
    rw [runNative_prepare,runNative_prepare]
    rfl
  have zero : c.content (.inr 1) = naturalSection compact 0 := by
    unfold c a
    rw [runNative_prepare,runNative_prepare]
    rfl
  refine ⟨ha,hb,hc,one,zero,?_⟩
  intro eq
  rw [eq] at one
  exact Nat.one_ne_zero (naturalSection_injective compact (one.symm.trans zero))

/-! ## Two unitary symmetries that disagree by two actual returns.
    Matrices act on complete states, including indexed sections. -/

abbrev AxesMatrix := Matrix (Fin 2) (Fin 2) ℂ
def switchAxes : AxesMatrix := !![0,1;1,0]
def reverseY : AxesMatrix := !![1,0;0,-1]

theorem switches :
    switchAxes.conjTranspose * switchAxes = 1 ∧ reverseY.conjTranspose * reverseY = 1 ∧
    switchAxes * reverseY = -(reverseY * switchAxes) := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [switchAxes,reverseY, Matrix.mul_apply,Fin.sum_univ_two]

theorem transport_product (U V : AxesMatrix) (s : D.State) :
    D.transport U (D.transport V s) = D.transport (U * V) s := by
  have eq : ∀ f : sectionSpan D.compact,
      sectionTransport D.compact U (sectionTransport D.compact V f) =
      sectionTransport D.compact (U * V) f := by
    intro f
    apply Subtype.ext
    funext z
    change (f : Section) (V.conjTranspose.mulVec (U.conjTranspose.mulVec z)) =
      (f : Section) ((U * V).conjTranspose.mulVec z)
    rw [conjTranspose_mul,mulVec_mulVec]
  simp only [Datum.transport,Drk.FPL.ActualSuccessorCovariance.transportState,
    conjTranspose_mul,mulVec_mulVec,det_mul,mul_assoc,eq]

theorem negative_is_two {a : D.State} (ha : D.Admissible a) :
    D.transport (-1) a = D.orbit 2 a := by
  have hg := (D.admissible_iff a).mp ha
  have hf := own_sector D.compact D.Index hg
  have eq : D.orbit 2 a =
      ⟨a.kernelIn,a.phase,-a.direction,fun i => sectionTransport D.compact (-1) (a.content i)⟩ := by
    change ((gluedProposal D.compact D.Index).successor^[2]) a = _
    rw [glued_orbit_eq_fixed D.compact D.Index a.phase a.direction hg.2.1 hg.2.2 hf]
    exact Drk.FPL.SuccessiveReturnEvaluation.actual_two_successors
      D.compact D.Index a.phase a.direction hf
  have unit : (-1 : AxesMatrix).conjTranspose * (-1) = 1 := by
    rw [conjTranspose_neg, conjTranspose_one, neg_mul_neg, one_mul]
  have hk := (D.admitted_internal_basis (D.admissible_transport _ unit ha)).trans
    (D.admitted_internal_basis ha).symm
  have det : (-1 : AxesMatrix).det = 1 := by simp [Matrix.det_fin_two]
  rw [eq]
  change State.mk (D.transport (-1) a).kernelIn ((-1 : AxesMatrix).det * a.phase)
    ((-1 : AxesMatrix).mulVec a.direction) _ = _
  rw [hk,det,one_mul,neg_mulVec,one_mulVec]

/-- Both transformations preserve every event separately. In opposite
    orders their results differ by exactly two steps of this same datum. -/
theorem order_is_two {a : D.State} (ha : D.Admissible a) :
    let b := D.transport reverseY (D.transport switchAxes a)
    let c := D.transport switchAxes (D.transport reverseY a)
    D.Admissible b ∧ D.Admissible c ∧ c = D.orbit 2 b ∧ c ≠ b ∧
      c.direction = -b.direction ∧ EveryFrame D b c := by
  intro b c
  have hb := D.admissible_transport _ switches.2.1 (D.admissible_transport _ switches.1 ha)
  have hc := D.admissible_transport _ switches.1 (D.admissible_transport _ switches.2.1 ha)
  have diff : c = D.orbit 2 b := by
    unfold b c
    rw [← negative_is_two D hb,transport_product,transport_product,transport_product,
      switches.2.2,neg_mul,one_mul,neg_mul]
  have facts := second_not_whole D hb
  exact ⟨hb,hc,diff,fun eq => facts.2.2.1 (diff.symm.trans eq),
    (congrArg (fun s : D.State => s.direction) diff).trans facts.2.1,
    diff.symm ▸ facts.1⟩

theorem phase_fixed (a : D.State) (n : ℕ) : (D.orbit n a).phase = a.phase := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Datum.orbit,Function.iterate_succ_apply']
    exact ih

theorem outside_history {a : D.State} (ha : D.Admissible a)
    (U : AxesMatrix) (hU : U.det = -1) (n : ℕ) : D.transport U a ≠ D.orbit n a := by
  intro eq
  have phase := (D.admissible_iff a).mp ha
  have he := (congrArg (fun s : D.State => s.phase) eq).trans (phase_fixed D a n)
  change U.det * a.phase = a.phase at he
  rw [hU,neg_one_mul] at he
  have h := phase.2.1
  rw [neg_eq_self.mp he,norm_zero] at h
  exact zero_ne_one h

theorem actual_changes {s t : D.State} (e : D.Event s t) :
    D.Event (D.transport switchAxes s) (D.transport switchAxes t) ∧
    D.Event (D.transport reverseY s) (D.transport reverseY t) ∧
    (∀ n, D.transport switchAxes s ≠ D.orbit n s) ∧
    (∀ n, D.transport reverseY s ≠ D.orbit n s) :=
  ⟨D.event_transport _ switches.1 e,D.event_transport _ switches.2.1 e,
    outside_history D (D.event_endpoints e).1 _ (by simp [switchAxes,Matrix.det_fin_two]),
    outside_history D (D.event_endpoints e).1 _ (by simp [reverseY,Matrix.det_fin_two])⟩

/-- One carried frame detects the order of any two permitted unitaries. -/
theorem axes_transport {a : D.State} (ha : D.Admissible a)
    {U : AxesMatrix} (hU : U.conjTranspose * U = 1) :
    axes D (D.transport U a) = U * axes D a := by
  change frame (U.det * a.phase) (U.mulVec a.direction) = U * frame a.phase a.direction
  have eq := Drk.FPL.ActualSuccessorCovariance.companion_unitary_covariance
    U hU a.phase a.direction ((D.admissible_iff a).mp ha).2.2
  unfold frame
  rw [eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem order_at_one_iff {a : D.State} (ha : D.Admissible a)
    {U V : AxesMatrix} (hU : U.conjTranspose * U = 1) (hV : V.conjTranspose * V = 1) :
    D.transport U (D.transport V a) = D.transport V (D.transport U a) ↔ U * V = V * U := by
  constructor
  · intro e
    have t := congrArg (axes D) e
    rw [axes_transport D (D.admissible_transport _ hV ha) hU,
        axes_transport D (D.admissible_transport _ hU ha) hV,
        axes_transport D ha hV, axes_transport D ha hU] at t
    have eq := congrArg (fun M => M * (axes D a).conjTranspose) t
    simpa only [Matrix.mul_assoc,mul_eq_one_comm.mp (axes_unitary D ha),mul_one] using eq
  · intro e
    rw [transport_product,transport_product,e]


/-! ## Which options accompany a return?
    M describes a possible alternative to a whole state. It is deliberately
    separate from an event. Restrict its use to admitted endpoints. -/

def Advances (M : D.State → D.State → Prop) :=
  ∀ a b, D.Admissible a → D.Admissible b → M a b →
    M (D.successor a) (D.successor b)

theorem after_four {a : D.State} (ha : D.Admissible a) :
    D.successor (D.successor (D.successor (D.successor a))) = a :=
  D.four_returns ha

/-- No backwards compatibility of M is assumed. -/
theorem forward_reflects {M : D.State → D.State → Prop} (h : Advances D M)
    {a b : D.State} (ha : D.Admissible a) (hb : D.Admissible b) :
    M a b ↔ M (D.successor a) (D.successor b) := by
  refine ⟨h _ _ ha hb,?_⟩
  intro m1
  have m2 := h _ _ (D.orbit_admissible ha 1) (D.orbit_admissible hb 1) m1
  have m3 := h _ _ (D.orbit_admissible ha 2) (D.orbit_admissible hb 2) m2
  have m4 := h _ _ (D.orbit_admissible ha 3) (D.orbit_admissible hb 3) m3
  change M (D.successor (D.successor (D.successor (D.successor a))))
    (D.successor (D.successor (D.successor (D.successor b)))) at m4
  rw [after_four D ha,after_four D hb] at m4
  exact m4

/-- Every new alternative has exactly one old source. -/
theorem options_from_prior {M : D.State → D.State → Prop} (h : Advances D M)
    {a : D.State} (ha : D.Admissible a) (v : D.State) :
    (D.Admissible v ∧ M (D.successor a) v) ↔
      ∃! u, M a u ∧ D.Event u v := by
  constructor
  · rintro ⟨hv,m⟩
    obtain ⟨u,e⟩ := (D.admissible_iff_prior_event v).mp hv
    have hu := (D.event_endpoints e).1
    have eq := D.event_output_unique e (D.successor_event hu)
    rw [eq] at m
    exact ⟨u,⟨(forward_reflects D h ha hu).mpr m,e⟩,
      fun _ p => same_destination D p.2 e⟩
  · rintro ⟨u,⟨m,e⟩,_⟩
    have hu := (D.event_endpoints e).1
    refine ⟨(D.event_endpoints e).2,?_⟩
    rw [D.event_output_unique e (D.successor_event hu)]
    exact h _ _ ha hu m

/-- Any alternative defined from the event graph alone in a manner
    invariant under its renamings is carried. The renaming here is
    successor on the admitted carrier, with inverse three steps. -/
def EventRenaming (F : D.State → D.State) :=
  (∀ i, D.Admissible i → D.Admissible (F i)) ∧
  (∀ j, D.Admissible j → ∃! i, D.Admissible i ∧ F i = j) ∧
  (∀ i j, D.Admissible i → D.Admissible j → (D.Event i j ↔ D.Event (F i) (F j)))

theorem successor_renames : EventRenaming D D.successor := by
  refine ⟨fun _ hi => (D.event_endpoints (D.successor_event hi)).2,?_,?_⟩
  · intro j hj
    obtain ⟨i,ij⟩ := (D.admissible_iff_prior_event j).mp hj
    have hi := (D.event_endpoints ij).1
    refine ⟨i,⟨hi,D.event_output_unique (D.successor_event hi) ij⟩,?_⟩
    rintro k ⟨hk,eq⟩
    exact same_destination D (eq ▸ D.successor_event hk) ij
  · intro i j hi hj
    have si := (D.event_endpoints (D.successor_event hi)).2
    constructor
    · intro e
      have he := D.event_output_unique e (D.successor_event hi)
      rw [he]
      exact D.successor_event si
    · intro e
      have he := same_destination D e (D.successor_event hj)
      rw [← he]
      exact D.successor_event hi

theorem intrinsic_options {M : D.State → D.State → Prop}
    (inv : ∀ F, EventRenaming D F → ∀ a b, D.Admissible a → D.Admissible b →
      (M a b ↔ M (F a) (F b))) : Advances D M :=
  fun a b ha hb => (inv _ (successor_renames D) a b ha hb).mp

/-- Pick a different admitted direction by changing the second entry
    alone. The new candidate keeps the rest of the source state intact. -/
def ChangeSecond (s : D.State) :=
  ∃ b : D.State, b.direction 1 ≠ s.direction 1 ∧ D.Admissible (exchangeCoordinate D s b)

theorem change_second_iff {s : D.State} (hs : D.Admissible s) :
    ChangeSecond D s ↔ share D s ≠ 0 := by
  constructor
  · rintro ⟨b,ne,good⟩ z
    have bz := ((coordinate_iff D hs b).mp good).symm.trans z
    exact ne ((Complex.normSq_eq_zero.mp bz).trans (Complex.normSq_eq_zero.mp z).symm)
  · intro nz
    have e := (second_not_whole D hs).2.1
    refine ⟨D.orbit 2 s,?_,(coordinate_iff D hs _).mpr ?_⟩
    · rw [e,Pi.neg_apply]
      intro eq
      exact nz (by simp [share,neg_eq_self.mp eq])
    · simp [share,e]

theorem change_next_iff {a b : D.State} (e : D.Event a b) :
    ChangeSecond D b ↔ a.direction 0 ≠ 0 := by
  have eq := coordinate_sum D (D.event_endpoints e).1
  rw [change_second_iff D (D.event_endpoints e).2,share_after D e,
      ← eq_sub_of_add_eq eq,Ne,Complex.normSq_eq_zero]

theorem changing_options (r : D.Index → ℂ) :
    let a : D.State := phaseAxisCandidate D.compact D.Index 1 r
    let b := D.successor a
    let c := D.successor b
    D.Event a b ∧ D.Event b c ∧ ¬ ChangeSecond D a ∧
      ChangeSecond D b ∧ ¬ ChangeSecond D c := by
  intro a b c
  have ex := coordinate_cross D r
  have ab : D.Event a b := ex.1
  have bc := D.successor_event (D.event_endpoints ab).2
  refine ⟨ab,bc,?_,(change_next_iff D ab).mpr ?_,?_⟩
  · exact fun h => (change_second_iff D (D.event_endpoints ab).1).mp h
      (by simp [a,share,ex.2.1])
  · simp [a,ex.2.1]
  · exact fun h => (change_next_iff D bc).mp h (by simp [b,a,ex.2.2.1])

/-- The relation of replaceability between two partners transports exactly. -/
theorem partner_equiv {a b u v : D.State} (e : D.Event a b) (d : D.Event u v) :
    D.Admissible (exchangeCoordinate D a u) ↔ D.Admissible (exchangeCoordinate D b v) := by
  rw [coordinate_iff D (D.event_endpoints e).1,coordinate_iff D (D.event_endpoints e).2,
    share_after D e,share_after D d]
  exact ⟨fun h => by rw [h],fun h => by linarith⟩

theorem partner_unique {a : D.State} (ha : D.Admissible a) (v : D.State) :
    (D.Admissible v ∧ D.Admissible (exchangeCoordinate D (D.successor a) v)) ↔
      ∃! u, D.Admissible (exchangeCoordinate D a u) ∧ D.Event u v :=
  options_from_prior D (M := fun x y => D.Admissible (exchangeCoordinate D x y))
    (fun _ _ hx hy => (partner_equiv D (D.successor_event hx) (D.successor_event hy)).mp) ha v

end FirstDistinction

#print axioms FirstDistinction.same_destination
#print axioms FirstDistinction.opposite_phases
#print axioms FirstDistinction.output_and_admission
#print axioms FirstDistinction.native_answers
#print axioms FirstDistinction.native_orbits_separated
#print axioms FirstDistinction.erase_orbit
#print axioms FirstDistinction.matched_cycles
#print axioms FirstDistinction.no_record_reader
#print axioms FirstDistinction.full_test
#print axioms FirstDistinction.equations_agree
#print axioms FirstDistinction.no_prepared_test
#print axioms FirstDistinction.phase_criterion
#print axioms FirstDistinction.phase_report
#print axioms FirstDistinction.profile_iff
#print axioms FirstDistinction.condition_from_return
#print axioms FirstDistinction.stored_phase_condition
#print axioms FirstDistinction.packet_orbit_only_one
#print axioms FirstDistinction.twice_packet
#print axioms FirstDistinction.extra_calculation
#print axioms FirstDistinction.whole_fields
#print axioms FirstDistinction.coordinate_cross
#print axioms FirstDistinction.no_invariant_representative
#print axioms FirstDistinction.no_neutral_lift
#print axioms FirstDistinction.empty_frame_example
#print axioms FirstDistinction.phase_code
#print axioms FirstDistinction.copy_code
#print axioms FirstDistinction.copied_case
#print axioms FirstDistinction.two_presentations
#print axioms FirstDistinction.coordinate_sum
#print axioms FirstDistinction.coordinate_iff
#print axioms FirstDistinction.share_after
#print axioms FirstDistinction.adjacent_exchange
#print axioms FirstDistinction.axes_unitary
#print axioms FirstDistinction.frame_first
#print axioms FirstDistinction.to_axis
#print axioms FirstDistinction.place_direction
#print axioms FirstDistinction.two_frames
#print axioms FirstDistinction.every_frame_iff_ray
#print axioms FirstDistinction.first_step_fails_some_frame
#print axioms FirstDistinction.no_diagonal_event
#print axioms FirstDistinction.second_step_passes
#print axioms FirstDistinction.second_not_whole
#print axioms FirstDistinction.native_preserves_options
#print axioms FirstDistinction.constants_commute
#print axioms FirstDistinction.read_depends
#print axioms FirstDistinction.switches
#print axioms FirstDistinction.transport_product
#print axioms FirstDistinction.negative_is_two
#print axioms FirstDistinction.order_is_two
#print axioms FirstDistinction.phase_fixed
#print axioms FirstDistinction.outside_history
#print axioms FirstDistinction.actual_changes
#print axioms FirstDistinction.axes_transport
#print axioms FirstDistinction.order_at_one_iff
#print axioms FirstDistinction.after_four
#print axioms FirstDistinction.forward_reflects
#print axioms FirstDistinction.options_from_prior
#print axioms FirstDistinction.successor_renames
#print axioms FirstDistinction.intrinsic_options
#print axioms FirstDistinction.change_second_iff
#print axioms FirstDistinction.change_next_iff
#print axioms FirstDistinction.changing_options
#print axioms FirstDistinction.partner_equiv
#print axioms FirstDistinction.partner_unique
