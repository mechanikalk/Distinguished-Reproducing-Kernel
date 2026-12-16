import NativeProjectiveBalanceSelection

/-! The solution carries its projective reconstruction and selection laws. Each implication keeps its hypotheses. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Generation Continuity AreaLaw OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open OrbitPlane.Polar.Reproduction.Paired
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance

structure ProjectiveBalanceReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : PairedActionsReport Q e f i
  balance : ∀ K o, Whole K e f o ↔ Datum K e f o
  synchronized : ∀ K o, Whole K e f o ↔ MotionData K e f o ∧ Conserves K e f o
  fixed : ∀ K o, Fixed K e f o ↔ Whole K e f o
  endpoint : ∀ K o, Paired.Frame K e f o →
    ∃ t, Transfer K e f o e f t e ∧ ∀ z, Transfer K e f o e f z e → z=t
  completion : ∀ K o, Paired.Frame K e f o →
    ((∃ L, Extends K L e f o) ↔ ProjectiveBalance.Admits K e f o ∧ Reversal K e o)
  orbit : ∀ K o, Paired.Frame K e f o →
    (Stable K e f o ↔ Reflects K e f o ∧ Orbit (Walk K e f o) e o)
  results : ∀ K o, Stable K e f o →
    let J := Walk K e f o
    Stable J e f o ∧ Agree J (Walk J e f o) ∧
      ∃ L, Polar.Closure J L e f o ∧ ∀ B, Polar.Closure J B e f o → Agree B L
  both : ∀ K o, Stable K e f o →
    Calculates K e f o (Projective.quadrance (KernelEdges K) e true) ∧
    Calculates K e f o (Projective.spread (KernelEdges K) e true)
  measures : ∀ K o, Stable K e f o → ∀ x y,
    ∃ q t, Ratios K e f o x y q t ∧ ShiftBy (KernelEdges K) e f o t q e ∧
      ∀ u v, Ratios K e f o x y u v → u=q ∧ v=t
  arithmetic : ∀ K o, Stable K e f o → ∀ A, Projected K e f o A →
    Calculates K e f o A ∧ Agree (Walk K e f o) (Reconstitute A) ∧
      (∀ x y q t, Flow.Rebuild A x y q t ↔ Ratios K e f o x y q t) ∧
      (Agree K (Reconstitute A) ↔ Fixed K e f o)
  selection : ∀ K o, Stable K e f o → ∀ L g i j, Stable L g i j →
    ∀ A, Projected K e f o A → Projected L g i j A →
      e=g ∧ o=j ∧ Equivalent (KernelEdges K) (KernelEdges L) ∧
        Agree (Walk K e f o) (Walk L g i j)
  reproduce : ∀ K : X → X → X → Prop, ReproductionLaw K ↔ ProjectiveBalance.Recovered K
  reduced : ∀ K : X → X → X → Prop, ProjectiveBalance.Returns K ↔
    ∃ L, ProjectiveBalance.Recovered L ∧ Agree K (Extract L)
  unique : ∀ K : X → X → X → Prop, ProjectiveBalance.Returns K →
    ∃ L, ProjectiveBalance.Recovered L ∧ Agree K (Extract L) ∧
      ∀ B, ProjectiveBalance.Recovered B → Agree K (Extract B) → Agree B L
  gap : ∀ K o, Fixed K e f o →
    (∀ z, ¬ Extract K e e z) ∧ Agree K (Expand (Extract K)) ∧
      (∀ M N, Action K o M N ↔ Action (Extract K) o M N)
  limit : ∀ K o, Datum K e f o →
    let J := Projective.form (KernelEdges K) e true
    Agree K (Expand (Extract J)) ∧
    (∀ x y q t, Ratios K e f o x y q t ↔ Ratios J e f o x y q t) ∧
    (∀ M N, Action (Extract J) o M N ↔ Action J o M N) ∧
    ¬ Conserves J e f o ∧ ¬ ProjectiveBalance.Recovered J ∧ ¬ ReproductionLaw J ∧
      ¬ Agree J (Expand (Extract J))
  recover : Sweep Q e → ∀ K o, Origin Q o → Agree K (Dual Q e true) →
    Fixed K e f o ∧ ReproductionLaw K ∧ ProjectiveBalance.Returns (Extract K)

theorem projectiveBalance_report (h : Three Q e f i) : ProjectiveBalanceReport Q e f i := by
  have r := pairedActions_report h
  refine ⟨r,fun _ _ => whole_iff,fun _ _ => whole_motion,fun _ _ => ProjectiveBalance.fixed_iff,
    fun _ _ => ProjectiveBalance.endpoint,fun _ _ => ProjectiveBalance.completion_iff,fun _ _ => stable_orbit,
    fun _ _ => Stable.closure,fun _ _ => Stable.both,fun _ _ => Stable.measurements,
    fun _ _ h _ => h.arithmetic,fun _ _ h _ _ _ _ l _ => h.shared l,
    fun _ => reproduction_iff,fun _ => returns_iff,fun _ => ProjectiveBalance.Returns.unique,
    fun _ _ d => ⟨d.gap,d.expand,d.actions⟩,?_,?_⟩
  · intro K o d
    obtain ⟨_,_,_,t,u⟩ := first_obstruction d
    exact ⟨first_expansion d,t,first_extract_actions d,u⟩
  · intro s K o ho k
    have d := fixed_datum.mpr (rebuilds_iff.mp (r.recover s K o ho k))
    exact ⟨d,d.reproduction,(reproduction_iff.mp d.reproduction).returns⟩

#print axioms ProjectiveBalanceReport
#print axioms projectiveBalance_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
