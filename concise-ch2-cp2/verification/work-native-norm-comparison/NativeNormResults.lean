import NativeNormCompose
import NativeNormClosed
import NativeNormTight
import NativeNormRegion

/-! Either compact measurement yields the same arithmetic. Finite resolution, tight comparison and unit contact have separate inputs. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b r z w k n : X}

def RatioArithmetic (L : X → X → X → Prop) :=
  TableDrawings L ∧ RatioClosure L ∧ ∀ i, TablePhase L i → DrawFormulas L i

def RatioFrames (L : X → X → X → Prop) :=
  ∃ i j, i≠j ∧ (∀ x, TablePhase L x ↔ x=i ∨ x=j) ∧ DrawFormulas L i ∧ DrawFormulas L j

def RatioOutput (K : X → X → X → Prop) :=
  UnitOutput K ∧ ∀ L, ValueGraph (PositiveValues K) L →
    RatioArithmetic L ∧ Agree (Reconstruction L) K ∧
    ∀ e f o, ReturnsAt K e f o →
      (∀ n, DrawNorm L n ↔ SquareValue (Links K) e f n) ∧
      (∀ x, DrawReal L x ↔ Adjoint (Links K) e f x x) ∧
      (∀ x y, DrawBelow L x y ↔ NormTest (Links K) e x y) ∧
      ∀ U, Source (Links K) e U → RatioFrames L

theorem norm_arithmetic (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) :
    RatioArithmetic L :=
  ⟨table_drawings d v,norm_closed d v,fun _ => norm_formulas d v⟩

theorem WholeComparison.ratios (w : WholeComparison K) : RatioOutput K := by
  refine ⟨w.regions,?_⟩
  intro L v
  have measure := w.positive_graph.mp v
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  refine ⟨norm_arithmetic (links_tests r.datum) ((orbit_measure_at r.datum).mp measure),
    (w.arithmetic.2 L measure).2.1,?_⟩
  intro e f o m
  have d := links_tests m.datum
  have read := (orbit_measure_at m.datum).mp measure
  exact ⟨norm_draw d read,norm_draw_real d read,norm_draw_below d read,
    fun _ src => norm_all_frames d read src⟩

theorem WholeComparison.reply_ratios (w : WholeComparison K) (r : FullReply K L) :
    RatioOutput L :=
  (w.fold r).1.ratios

theorem norm_stable_tables (d : DualTests Q e f o)
    (v : PencilMeasure Q e f o L) (w : PencilMeasure Q e f o A) :
    (∀ n, DrawNorm L n ↔ DrawNorm A n) ∧ (∀ x, DrawReal L x ↔ DrawReal A x) ∧
    (∀ x y, DrawBelow L x y ↔ DrawBelow A x y) ∧
    ∀ i x a b, DrawParts L i x a b ↔ DrawParts A i x a b :=
  ⟨fun n => (norm_draw d v n).trans (norm_draw d w n).symm,
    fun x => (norm_draw_real d v x).trans (norm_draw_real d w x).symm,
    fun x y => (norm_draw_below d v x y).trans (norm_draw_below d w x y).symm,
    fun i x a b => (norm_cartesian d v i x a b).trans (norm_cartesian d w i x a b).symm⟩

def RatioOrder (Q : X → X → Prop) (e f o : X) :=
  (∀ x, SquareValue Q e f x → Located Q e x) ∧
  (∀ x y, SignedRatio Q e x → SignedRatio Q e y → Compares Q e x y) ∧
  (∀ x y q t, Projective.metric Q e true x y q t →
    Located Q e q ∧ Located Q e t ∧ Probes Q e q t) ∧
  ∀ x q t, Projective.metric Q e true o x q t → RegionProbe Q e x q t ∧
    (SignedRatio Q e q → SignedRatio Q e t → RegionChoice Q x) ∧
    ∀ r, Flow.Positive Q e r → ¬ Flow.Ball Q e t q r → UnitInterior Q x ∨ UnitExterior Q x

def TightOrder (Q : X → X → Prop) (e f : X) :=
  (∀ x y, Adjoint Q e f x x → Adjoint Q e f y y →
    (¬ ¬ Compares Q e x y) ∧ (x=y ↔ ¬ NormLess Q e x y ∧ ¬ NormLess Q e y x)) ∧
  ∀ x, (¬ ¬ RegionChoice Q x) ∧ (ContactUnit Q x ↔ ¬ UnitInterior Q x ∧ ¬ UnitExterior Q x)

variable (d : DualTests Q e f o) (m : Mobile Q e f i)
variable (turn : Basis.Turning Q e f i) (cov : Basis.Coverage Q e i)
include d m turn cov

theorem norm_order : RatioOrder Q e f o := by
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  refine ⟨fun _ => norm_located p a m turn cov,fun _ _ => norm_signed_compare p a m,?_,?_⟩
  · intro x y q t g
    obtain ⟨l,r⟩ := norm_metric_located p a m turn cov g
    exact ⟨l,r,norm_compact_probes p a m turn cov g⟩
  exact fun _ _ _ g => ⟨norm_region_probe p a m turn cov g,norm_ratio_region p a m g,
    fun _ => norm_region_apart p a m turn cov g⟩

theorem norm_tight_order (sep : Continuity.Separated Q e f) : TightOrder Q e f := by
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  refine ⟨?_,fun x => ⟨norm_region_dense p a m turn cov sep x,
    norm_contact_exact p a m turn cov sep x⟩⟩
  intro x y hx hy
  have cmp := norm_tight p a m turn cov sep hx hy
  refine ⟨cmp,fun eq => ⟨fun h => h.2 eq,fun h => h.2 eq.symm⟩,?_⟩
  rintro ⟨l,r⟩
  obtain ⟨_,s⟩ := m.panel.moves.solve p.origin hx.1 hy.1
  rcases p.split (norm_fixed_gap p hx hy s).1 with z|nz
  · exact (norm_equal p s).mpr z
  have ne := (norm_strict p s).mpr nz
  exact False.elim (cmp (fun h => h.elim (fun k => l ⟨k,ne⟩) (fun k => r ⟨k,ne.symm⟩)))

#print axioms RatioArithmetic
#print axioms RatioFrames
#print axioms RatioOutput
#print axioms norm_arithmetic
#print axioms WholeComparison.ratios
#print axioms WholeComparison.reply_ratios
#print axioms norm_stable_tables
#print axioms RatioOrder
#print axioms TightOrder
#print axioms norm_order
#print axioms norm_tight_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
