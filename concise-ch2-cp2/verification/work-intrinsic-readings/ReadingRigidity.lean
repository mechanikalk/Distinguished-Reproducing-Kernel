import ReadingDichotomy
import ReadingFixed
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

open NativeIncidenceDiagram (Relabel)

/- Fixing the unit already suffices for exact preservation of measured
   labels. This uses self-reading norms and requires no second fixed axis. -/
theorem unit_measurements (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (d : Distinguishes Q e A) (r : Relabel Q Q) (re : r.send e=e) :
    (∀ x y z, A x y z ↔ A (r.send x) (r.send y) z) ∧
    (∀ b x y, Projective.domain Q e b x y ↔ Projective.domain Q e b (r.send x) (r.send y)) ∧
    ∀ b x y q t, Projective.metric Q e b x y q t ↔
      Projective.metric Q e b (r.send x) (r.send y) q t := by
  have p := h.spine
  have bridge : Bridge Q Q (fun x y => r.send x=y) :=
    ⟨fun _ => ⟨_,rfl⟩,r.onto,fun a b => a ▸ b ▸ r.respects _ _⟩
  have central : CentralLabels A (fun x y => r.send x=y) o := by
    apply (marked_iff h g bridge re).mpr
    exact fun a sq => pinned_real h g d r re a ((reading_self_iff h g).mpr (norm_square_fixed p sq))
  have act := (marked_symmetry h g _).mpr ⟨bridge,central⟩
  exact ⟨fun _ _ => act.2.2 rfl rfl,
    fun b _ _ => carry_domain p p bridge re b rfl rfl,
    fun b _ _ => graph_metric h g act rfl rfl b⟩

theorem row_dual (p : Spine Q e f o) (sx : SameRow Q x u) (sy : SameRow Q y v)
    (b : Bool) (z : X) : Dual Q e b x y z ↔ Dual Q e b u v z :=
  dual_probes p b (fun _ _ _ => Iff.rfl) x y u v (total_probe_rows p.symmetric sx sy) z

/- The square acts identically on the ray, on incidence rows and on
   both tables. No choice of a generator enters this statement. -/
theorem frame_order (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (d : Distinguishes Q e A) (r : Relabel Q Q)
    (re : r.send e=e) (rf : r.send f=f) :
    (∀ x, Radial Q e x → r.send (r.send x)=x) ∧
    (∀ x, SameRow Q x (r.send (r.send x))) ∧
    ∀ b x y z, Dual Q e b x y z ↔ Dual Q e b (r.send (r.send x)) (r.send (r.send y)) z := by
  obtain ⟨axis,rows⟩ := motion_order h g ab re rf (pinned_real h g d r re)
  exact ⟨axis,rows,fun b x y => row_dual h.spine (rows x) (rows y) b⟩

/- The choice at the generator controls the order of the arguments in
   both signed tables. The output label is unchanged in either case. -/
theorem frame_symmetries (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (gi : Generator Q e i) (d : Distinguishes Q e A)
    (r : Relabel Q Q) (re : r.send e=e) (rf : r.send f=f) :
    (∀ x, Radial Q e x → r.send (r.send x)=x) ∧
    (∀ x, SameRow Q x (r.send (r.send x))) ∧
    ((r.send i=i ∧ (∀ x, Radial Q e x → r.send x=x) ∧ (∀ x, SameRow Q x (r.send x)) ∧
      ∀ b x y z, Dual Q e b x y z ↔ Dual Q e b (r.send x) (r.send y) z) ∨
     (r.send i≠i ∧ (∀ x, Twin Q e f x (r.send x)) ∧
      ∀ b x y z, Dual Q e b x y z ↔ Dual Q e b (r.send y) (r.send x) z)) := by
  obtain ⟨axis,rows,_⟩ := frame_order h g ab d r re rf
  refine ⟨axis,rows,?_⟩
  rcases motion_cases h g ab gi re rf (pinned_real h g d r re) with
    ⟨ri,fixed,same⟩|⟨ni,twin⟩
  · exact .inl ⟨ri,fixed,same,fun b x y => row_dual h.spine (same x) (same y) b⟩
  exact .inr ⟨ni,twin,fun b x y => twin_dual_flip h.spine ab (twin x) (twin y) b⟩

/- Equality at one generator is precisely equality of the induced actions
   on all rows. No separation assumption on the underlying points is used. -/
theorem frame_rows_iff (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (gi : Generator Q e i) (d : Distinguishes Q e A)
    (r s : Relabel Q Q) (re : r.send e=e) (rf : r.send f=f)
    (se : s.send e=e) (sf : s.send f=f) :
    r.send i=s.send i ↔ ∀ x, SameRow Q (r.send x) (s.send x) := by
  have p := h.spine
  constructor
  · intro eq
    rcases motion_cases h g ab gi re rf (pinned_real h g d r re) with
      ⟨ri,_,rx⟩|⟨ri,rx⟩ <;>
      rcases motion_cases h g ab gi se sf (pinned_real h g d s se) with
        ⟨si,_,sx⟩|⟨si,sx⟩
    · exact fun x t => (rx x t).symm.trans (sx x t)
    · exact False.elim (si (eq.symm.trans ri))
    · exact False.elim (ri (eq.trans si))
    · exact fun x => (rx x).same p (sx x)
  intro same
  obtain ⟨_,ai,_⟩ := generator_phase p h.anchor ab gi
  exact p.axis_unique ((map_radial r re i).mp ai.radial) ((map_radial s se i).mp ai.radial)
    (fun t _ => same i t)

#print axioms unit_measurements
#print axioms row_dual
#print axioms frame_order
#print axioms frame_symmetries
#print axioms frame_rows_iff
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
