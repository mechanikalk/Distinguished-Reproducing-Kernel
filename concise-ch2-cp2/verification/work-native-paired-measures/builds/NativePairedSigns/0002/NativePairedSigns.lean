import NativePairedBalance

/-! The direct drawing agrees with the return on the compact side. Missing opposite diagonals detect the boundary. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y z q t u v : X}

def UniquePair (V : X → X → X → X → Prop) (x y : X) :=
  ∃ q t, V x y q t ∧ ∀ a b, V x y a b → a=q ∧ b=t

theorem unique_reading {V : X → X → Prop} {s : Bool}
    {R : X → X → X → X → Prop} (same : ∀ q t, R x y q t ↔ Projective.metric V e s x y q t)
    (a : Determined V e s x y) : UniquePair R x y := by
  obtain ⟨q,t,r,u,v⟩ := a
  refine ⟨q,t,(same _ _).mpr r,?_⟩
  intro j k h
  have w := (same j k).mp h
  exact ⟨(u j).mp ⟨k,w⟩,(v k).mp ⟨j,w⟩⟩

variable (m : WholeComparison K)
include m

theorem WholeComparison.positive (x y : X) : UniquePair (PositiveValues K) x y := by
  obtain ⟨_,_,_,h⟩ := comparison_one.mp m
  have g := (links_tests h.datum).1.geometry
  exact unique_reading (positive_values h.datum x y) (signed_domains g.spine g.anchor x y).1

theorem WholeComparison.negative (x y : X) :
    UniquePair (NegativeValues K) x y ↔ FreePair (Links K) x y := by
  obtain ⟨_,_,_,h⟩ := comparison_one.mp m
  have g := (links_tests h.datum).1.geometry
  have v := negative_values h.datum x y
  have r := (signed_domains g.spine g.anchor x y).2
  exact ⟨fun ⟨_,_,a,_⟩ => r.mp ((projection_domains g.spine g.anchor false x y).1.mp
    ⟨_,_,(v _ _).mp a⟩),fun b => unique_reading v (r.mpr b)⟩

theorem WholeComparison.negative_domain (x y : X) :
    (∃ q t, NegativeValues K x y q t) ↔ FreePair (Links K) x y := by
  obtain ⟨_,_,_,h⟩ := comparison_one.mp m
  have g := (links_tests h.datum).1.geometry
  exact (exists_congr fun q => exists_congr fun t => negative_values h.datum x y q t).trans
    ((projection_domains g.spine g.anchor false x y).1.trans (signed_domains g.spine g.anchor x y).2)

theorem WholeComparison.missing (v : ValueGraph (NegativeValues K) L) (x : X) :
    MissingDiagonal L x ↔ ContactUnit (Links K) x := by
  obtain ⟨_,_,_,h⟩ := comparison_one.mp m
  have g := (links_tests h.datum).1.geometry
  have a := absent_diagonal g.spine g.anchor x
  have b := negative_values h.datum x x
  rcases v with r|r
  · exact (not_congr (exists_congr fun t => (r x x t).trans (exists_congr fun q => b q t))).trans a.2
  exact (not_congr (exists_congr fun q => (r x x q).trans (exists_congr fun t => b q t))).trans a.1

theorem WholeComparison.agree_values (x y : X) :
    (∀ t, (∃ q, PositiveValues K x y q t) ↔ OrbitSpread K x y t) ∧
    (∀ q, (∃ t, PositiveValues K x y q t) ↔ OrbitQuadrance K x y q) := by
  obtain ⟨_,_,_,h⟩ := comparison_one.mp m
  have d := h.datum
  have p := pencil_values (links_tests d)
  have b := positive_values d x y
  exact ⟨fun t => (exists_congr fun q => b q t).trans
      ((p.1 x y t).symm.trans (orbit_spread_at d x y t).symm),
    fun q => (exists_congr fun t => b q t).trans
      ((p.2.1 x y q).symm.trans (orbit_quadrance_at d x y q).symm)⟩

theorem WholeComparison.positive_graph : ValueGraph (PositiveValues K) L ↔ OrbitMeasure K L := by
  constructor
  · exact fun v => v.imp (fun r x y t => (r x y t).trans ((m.agree_values x y).1 t))
      (fun r x y q => (r x y q).trans ((m.agree_values x y).2 q))
  exact fun v => v.imp (fun r x y t => (r x y t).trans ((m.agree_values x y).1 t).symm)
    (fun r x y q => (r x y q).trans ((m.agree_values x y).2 q).symm)

theorem WholeComparison.decode_pair (v : ValueGraph (PositiveValues K) L) (x y q t : X) :
    (TableMetric L true x y q t ↔ PositiveValues K x y q t) ∧
    (TableMetric L false x y q t ↔ NegativeValues K x y q t) := by
  obtain ⟨e,f,o,h⟩ := comparison_one.mp m
  have d := h.datum
  have a := pencil_detect (links_tests d) ((orbit_measure_at d).mp (m.positive_graph.mp v))
  have read (s : Bool) : TableMetric L s x y q t ↔ Projective.metric (Links K) e s x y q t := by
    have b := a.contact.metric e s x y q t
    refine ⟨?_,fun r => ⟨e,(a.unit _).mpr rfl,b.mpr r⟩⟩
    rintro ⟨_,k,r⟩
    exact b.mp ((a.unit _).mp k ▸ r)
  exact ⟨(read true).trans (positive_values d x y q t).symm,
    (read false).trans (negative_values d x y q t).symm⟩

def PairedOutput (K : X → X → X → Prop) :=
  (∀ x y, UniquePair (PositiveValues K) x y ∧
    (UniquePair (NegativeValues K) x y ↔ FreePair (Links K) x y) ∧
    ((∃ q t, NegativeValues K x y q t) ↔ FreePair (Links K) x y)) ∧
  (∀ L, ValueGraph (NegativeValues K) L → ∀ x, MissingDiagonal L x ↔ ContactUnit (Links K) x) ∧
  ∀ L, ValueGraph (PositiveValues K) L →
    Agree (Reconstruction L) K ∧ WholeComparison (Reconstruction L) ∧ TableDrawings L ∧
    Agree (OrbitProduct K) (DrawRead L DrawMultiply) ∧
    (∀ x y, OrbitInverse K x y ↔ DrawReciprocal L x y) ∧
    ∀ x y q t, (TableMetric L true x y q t ↔ PositiveValues K x y q t) ∧
      (TableMetric L false x y q t ↔ NegativeValues K x y q t)

theorem WholeComparison.paired : PairedOutput K := by
  refine ⟨fun x y => ⟨m.positive x y,m.negative x y,m.negative_domain x y⟩,fun _ => m.missing,?_⟩
  intro L v
  obtain ⟨_,a,b,c,g,j,_⟩ := m.arithmetic.2 L (m.positive_graph.mp v)
  exact ⟨a,b,c,g,j,m.decode_pair v⟩

theorem WholeComparison.paired_reply (r : FullReply K L) : PairedOutput L :=
  (m.fold r).1.paired

theorem WholeComparison.paired_unique (n : WholeComparison A)
    (r : ValueGraph (PositiveValues K) L) (s : ValueGraph (PositiveValues A) L) : Agree K A :=
  orbit_table_unique m n (m.positive_graph.mp r) (n.positive_graph.mp s)

#print axioms UniquePair
#print axioms unique_reading
#print axioms WholeComparison.positive
#print axioms WholeComparison.negative
#print axioms WholeComparison.negative_domain
#print axioms WholeComparison.missing
#print axioms WholeComparison.agree_values
#print axioms WholeComparison.positive_graph
#print axioms WholeComparison.decode_pair
#print axioms PairedOutput
#print axioms WholeComparison.paired
#print axioms WholeComparison.paired_reply
#print axioms WholeComparison.paired_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
