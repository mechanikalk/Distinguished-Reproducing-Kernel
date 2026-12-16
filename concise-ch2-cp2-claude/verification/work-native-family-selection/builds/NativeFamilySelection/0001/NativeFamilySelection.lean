import NativeProbeMembership
import NativeChartEquations

/-! The observed pair is read from the same moving state that carries
the proof numerals. Selection uses their decoded finite tests and both
signed returns. The original normalized comparison remains available. -/
noncomputable section
set_option genInjectivity false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
namespace Concise.NativeFamilySelection
open NativeCompletedScalarAlgebra
open NativeJointSigned (Family Input direction direction_unit orbit successor content)
open NativeSignedMembership (SixIndex SixAt CarriesSix Event sourceView)
open NativeSimultaneousSolution (Certificate)
open NativeFourFamilySearch (Search Candidate Balanced Normalized)
open NativeJointDimension (center varies_iff dual_search)
open NativeSelection (ChartPoint vector point_vector point_kernel)
open NativeProbeMembership (Stored prepare all_at reduce_from_stored)
open NativeProbeChecker (evidenceCode accepted)
open NativeChartEquations (Equations equations_iff)
open NativeCompletedPointGeometry (origin Point)
universe u
variable {I : Type} {sign : Bool}

/-- Compare two responses with the moving state's actual compact direction.
No normalized anchor occurs in the variable-dimensional candidate test. -/
def Matches (f : Family I) (s : Input sign I) (m : Nat) : Prop :=
  Balanced m ∧ ∃ x : ChartPoint true m,
    NativeSelection.canonical true m (center true m) x=f.1 true origin (direction s) ∧
    NativeSelection.canonical true m x x=f.1 true (direction s) (direction s)

theorem reads (f : Family I) (hf : Equations f) (s : Input sign I) :
    f.1 true origin (direction s)=1 ∧ f.1 true (direction s) (direction s)=8 := by
  rw [NativeChartEquations.unique _ hf]
  change NativeJointSigned.canonical true _ _=1 ∧ NativeJointSigned.canonical true _ _=8
  rw [NativeJointSigned.kernel_eq,NativeJointSigned.kernel_eq]
  have hz : NativeCompletedPointGeometry.pairing (direction s) origin=0 := by
    unfold NativeCompletedPointGeometry.pairing origin
    grind only
  have hu : NativeCompletedPointGeometry.pairing (direction s) (direction s)=1 :=
    direction_unit s
  rw [hz,hu]
  change (1+(0 : Scalar))^3=1 ∧ (1+(1 : Scalar))^3=8
  grind only

theorem matches_iff (f : Family I) (hf : Equations f) (s : Input sign I) (m : Nat) :
    Matches f s m ↔ m=2 := by
  constructor
  · rintro ⟨hb,x,hz,hx⟩
    have hr := reads _ hf s
    have h₇ : (7 : Scalar)≠0 := NativeCauchyScalars.cast_nat_ne_zero (n:=7) (by decide)
    have hn : (1 : Scalar)≠8 := by grind only
    have hv : NativeJointDimension.Varies true m :=
      ⟨center true m,x,x,x,fun h => hn ((hz.trans hr.1).symm.trans (h.trans (hx.trans hr.2)))⟩
    exact ((dual_search m).mp hb).resolve_left ((varies_iff true m).mp hv)
  · rintro rfl
    let x := NativeCompletedQuadrance.compactProbe (direction s)
    refine ⟨(dual_search 2).mpr (Or.inr rfl),x,?_,?_⟩
    · exact (NativeJointDimension.one_at_center x).trans (reads _ hf s).1.symm
    · rw [NativeChartEquations.unique _ hf]
      exact point_kernel true (vector (direction s)) (vector (direction s))

theorem selects (f : Family (SixIndex I)) (hf : Equations f)
    (s : Input sign (SixIndex I)) (hs : ∀ n, Stored s n) (c : Candidate) :
    Search.{u} (Matches f s) c ↔ c=.complex 2 := by
  rw [reduce_from_stored s hs]
  constructor
  · rintro ⟨m,rfl,h⟩
    exact congrArg Candidate.complex ((matches_iff _ hf s m).mp h)
  · rintro rfl
    exact ⟨2,rfl,(matches_iff _ hf s 2).mpr rfl⟩

def CarriesSelection (f : Family (SixIndex I)) : Prop :=
  ∀ sign (s : Input sign I) (t : Nat),
    let a := orbit (prepare s evidenceCode) t
    Event f a (successor a) ∧ SixAt a ∧ (∀ n, Stored a n) ∧
    sourceView (sourceView a)=orbit s t ∧
    (∀ i, content a (.inl (.inl i))=content (orbit s t) i) ∧
    (∀ c, Search.{u} (Matches f a) c ↔ c=.complex 2)

theorem carries (f : Family (SixIndex I)) (hf : Equations f) : CarriesSelection.{u} f := by
  have h6 := ((NativeSimultaneousSolution.simultaneous f).mpr ((equations_iff _).mp hf)).2
  intro sign s t
  obtain ⟨he,hc,hs,hi,h⟩ := all_at f h6 s t evidenceCode
  have ha := fun n => (h n).mpr (accepted n)
  exact ⟨he,hc,ha,hs,hi,selects f hf _ ha⟩

structure Solution (f : Family (SixIndex I)) : Prop where
  geometric : Certificate f
  six : CarriesSix f
  selection : CarriesSelection.{u} f
  normalized : ∀ c, Search.{u} Normalized c ↔ c=.complex 2
  residual : ∀ c, Search.{u} Balanced c ↔ c=.complex 0 ∨ c=.complex 2

theorem solution_iff (f : Family (SixIndex I)) : Solution.{u} f ↔ Equations f := by
  constructor
  · exact fun h => (equations_iff _).mpr h.geometric.equations
  · intro h
    obtain ⟨hg,h6⟩ := (NativeSimultaneousSolution.simultaneous f).mpr ((equations_iff _).mp h)
    exact ⟨hg,h6,carries f h,NativeFourFamilySearch.normalized_selection,
      NativeFourFamilySearch.balanced_selection⟩

theorem unique_solution (I : Type) :
    ∃ f : Family (SixIndex I), Solution.{u} f ∧ ∀ g, Equations g → g=f :=
  ⟨NativeJointSigned.selected _,(solution_iff _).mpr (NativeChartEquations.satisfies _),
    NativeChartEquations.unique⟩

/-- A concrete entire history witnesses the four-family conclusion even
when no original index or source state is supplied. -/
theorem witness (I : Type) (sign : Bool) :
    ∃ (f : Family (SixIndex I)) (a : Input sign (SixIndex I)), Solution.{u} f ∧ ∀ t,
      let b := orbit a t
      Event f b (successor b) ∧ SixAt b ∧ (∀ n, Stored b n) ∧
      (∀ c, Search.{u} (Matches f b) c ↔ c=.complex 2) := by
  obtain ⟨f,hf,_⟩ := unique_solution.{u} I
  let s := NativeJointSigned.seed sign I
  refine ⟨f,prepare s evidenceCode,hf,fun t => ?_⟩
  obtain ⟨he,h6,hp,_,_,hc⟩ := hf.selection sign s t
  exact ⟨he,h6,hp,hc⟩

end Concise.NativeFamilySelection
