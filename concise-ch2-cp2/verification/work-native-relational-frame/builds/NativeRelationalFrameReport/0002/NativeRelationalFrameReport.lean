import NativeRelationalFramePointed

/-! The solution carries its incidence reconstruction and arithmetic laws. Each implication keeps its hypotheses. -/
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

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational

structure RelationalFrameReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : ProjectiveBalanceReport Q e f i
  geometry : ∀ K o, Relational.Trace K e f o → Spine (KernelEdges K) e f o ∧ Reach K e o
  generating : ∀ K o, Generates K e f o ↔ Datum K e f o
  masks : ∀ o, Spine Q e f o → (Paired.Frame (Relational.Mask Q e o) e f o ↔ ∃ x, Q e x)
  response : ∀ K o, Responds K e f o →
    Generates (Walk K e f o) e f o ∧ (Agree K (Walk K e f o) ↔ Datum K e f o)
  measures : ∀ K o, Responds K e f o → ∀ x y,
    ∃ q t, Ratios K e f o x y q t ∧ ShiftBy (KernelEdges K) e f o t q e ∧
      ∀ u v, Ratios K e f o x y u v → u=q ∧ v=t
  arithmetic : ∀ K o, Responds K e f o → ∀ A, Projected K e f o A →
    Calculates K e f o A ∧ Agree (Walk K e f o) (Reconstitute A) ∧
      (∀ x y q t, Flow.Rebuild A x y q t ↔ Ratios K e f o x y q t)
  pointed : ∀ o, Relational.Presents Q e f o ↔ ∃ K, RealizesTable Q e f o K ∧
    ∀ L, RealizesTable Q e f o L → Agree L K
  units : ∀ K o L g a b, RealizesTable Q e f o K → RealizesTable Q g a b L → (Agree K L ↔ e=g)
  bootstrap : ∀ A, Relational.Pointed Q e →
    (Agree A (Projective.quadrance Q e true) ∨ Agree A (Projective.spread Q e true)) →
    let K := RestoreTable Q e
    Agree K (Reconstitute A) ∧ Relational.Maximal K ∧ Relational.Minimal (Residue K) ∧
    (∀ x y q t, Flow.Rebuild A x y q t ↔ Projective.metric Q e true x y q t) ∧
    ∃ f o, RealizesTable Q e f o K ∧ Calculates K e f o A ∧ Calculates (Residue K) e f o A ∧
      ∀ L, Relational.Fits L ∧ ProjectiveBalance.Reading L A ↔ Subtable (Residue K) L ∧ Subtable L K
  least : ∀ K o, Datum K e f o → ∀ L, Subtable L K →
    (Equivalent (KernelEdges K) (KernelEdges L) ↔ Subtable (Residue K) L)
  completion : ∀ K : X → X → X → Prop, Relational.Fits K ↔ Relational.Completion K (RestoreLabels K) ∧
    ∀ L, Relational.Completion K L → Agree L (RestoreLabels K)
  selection : ∀ K : X → X → X → Prop, Relational.Maximal K ↔ ProjectiveBalance.Recovered K
  limit : ∀ K o, Datum K e f o →
    let J := Projective.form (KernelEdges K) e true
    Responds J e f o ∧ (∀ M N, Action K o M N ↔ Action J o M N) ∧
    (∀ x y q t, Ratios K e f o x y q t ↔ Ratios J e f o x y q t) ∧
    Agree (Walk J e f o) K ∧ ¬ Relational.Fits J
  recover : Sweep Q e → ∀ K o, Origin Q o → Agree K (Dual Q e true) →
    Generates K e f o ∧ Relational.Maximal K ∧ Relational.Minimal (Residue K) ∧
    Agree K (RestoreLabels (Residue K)) ∧ (∀ M N, Action K o M N ↔ Action (Residue K) o M N)

theorem relationalFrame_report (h : Three Q e f i) : RelationalFrameReport Q e f i := by
  have r := projectiveBalance_report h
  refine ⟨r,fun _ _ t => ⟨t.spine,t.reach⟩,fun _ _ => generates_iff,fun _ => incidence_frame_iff,
    fun _ _ t => ⟨t.returns,t.exact⟩,fun _ _ => Responds.measures,fun _ _ t _ => t.decode,
    fun _ => presents_unique,fun _ _ _ _ _ _ t => t.unit,fun _ => Relational.Pointed.bootstrap,
    fun _ _ d _ => residue_minimum d,fun _ => fits_unique,fun _ => Relational.maximal_iff,
    fun _ _ => competing,?_⟩
  intro s K o ho k
  have m := (r.recover s K o ho k).1
  have d := fixed_datum.mp m
  have t : Relational.Maximal K := Relational.maximal_iff.mpr ⟨_,_,_,m⟩
  exact ⟨generates_iff.mpr d,t,t.1.minimum,(residue_return d).2,residue_action d⟩

#print axioms RelationalFrameReport
#print axioms relationalFrame_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
