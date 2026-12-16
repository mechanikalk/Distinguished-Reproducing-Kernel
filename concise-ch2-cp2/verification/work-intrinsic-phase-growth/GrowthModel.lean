import GrowthTwist
import GrowthRational
import GrowthTower

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Probes (Entries)
open MotionTest RankTest SymmetryTest ReflectionTest OrbitTest ExtensionTest
open SymReturn ActionFrame
open Driven EdgeTest Common
open Temperature Release
open ClaudeModel.CycleForms
variable {F : Type} [Fld F]
open ClaudeModel.SixPhase

theorem ground_bound (x : Ground) : ∃ n, Escape.IsSquare (Escape.num n + -x) :=
  limited_upper (ground_induction Limited limited_fraction limited_add limited_mul limited_root x)

theorem bounded_parameters :
    ∃ (D : Type) (_ : Fld D) (t j : D), (∀ c : D, c*c ≠ -𝟙) ∧
      t*t = two ∧ t† = t ∧ j† = -j ∧ j*j = -t ∧
      Range.Unique (Entries (compactPoint (F:=D))) := by
  obtain ⟨t,ht⟩ := Fld.pyth 𝟙 (𝟙 : Ground)
  change t*t = 𝟙*𝟙 + 𝟙*𝟙 at ht
  rw [mul1] at ht
  have ns : ∀ y : Ground, y*y ≠ -t := by
    intro y sq
    apply no_fourth y
    rw [sq,neg_mul,mul_neg,neg_neg]
    exact ht
  have gap : ∀ y : Ground, y*y ≠ t := by
    intro y sq
    apply no_fourth y
    rw [sq]
    exact ht
  letI := Twist.field fixed t ns
  refine ⟨Cplx Ground,Twist.field fixed t ns,Cplx.ofReal t,Cplx.i Ground,
    Twist.no_root fixed gap,?_,?_,?_,?_,twist_bound ground_bound t ns⟩
  · change Twist.times t (Cplx.ofReal t) (Cplx.ofReal t) =
      Cplx.plus (Cplx.ofReal 𝟙) (Cplx.ofReal 𝟙)
    apply Cplx.ext
    · refine Eq.trans ?_ ht
      dsimp only [Twist.times,Cplx.ofReal]
      fring
    dsimp only [Twist.times,Cplx.ofReal,Cplx.plus]
    fring
  · exact Cplx.ext rfl neg_zero
  · exact Cplx.ext neg_zero.symm rfl
  change Twist.times t (Cplx.i Ground) (Cplx.i Ground) = Cplx.opposite (Cplx.ofReal t)
  apply Cplx.ext <;> dsimp only [Twist.times,Cplx.i,Cplx.opposite,Cplx.ofReal] <;> fring


/-- A single constructed signed pair has full positive reproduction,
    unique radial closure and every finite test at the quarter reading. -/
theorem bounded_six :
    ∃ (D : Type) (_ : Fld D) (z r s : D),
      let K := Entries (compactPoint (F:=D))
      Separation D ∧ z*z† = 𝟙 ∧ Angular (avg z r s) ∧ ¬FourRule D ∧
      Range.Unique K ∧ (∀ x, Range.Generated K x) ∧
      ∀ S : Pt D → Prop, Batch S →
        ∃ n, ∀ j, n ≤ j → ∀ A : Nat → Pt D → Prop, (∃ a, A 0 a) →
        (∀ k a b, A k a → K a a b → A (k+1) b) →
        ∃ m, A (j+2) m ∧ ∀ x, S x → ∃ w u, Weight K pe pf x 2 w ∧
          Times (Links K) pe pf m w u ∧ NormBelow (Links K) pe pf pe u := by
  obtain ⟨D,field,_,_,no,sq,fix,sk,jj,uniq⟩ := bounded_parameters
  obtain ⟨z,r,s,unit,mass,cancel⟩ := SixPhase.weights sq fix sk jj
  have sep := separated no unit mass cancel
  have law := (ReflectionExamples.model_frame D).1
  have reach := (Range.unique_iff law).mp uniq
  have bad : ¬ FourRule D := fun h => by
    obtain ⟨a,v⟩ := (four_phase D).mp h
    exact no a v
  exact ⟨D,field,z,r,s,sep,unit,SixPhase.ph3 unit mass cancel,bad,uniq,reach,
    fun _ fs => Range.uniform law fs (fun x _ => reach x)⟩

#print axioms ground_bound
#print axioms bounded_parameters
#print axioms bounded_six
end Concise.FieldModel.PhaseGrowth
