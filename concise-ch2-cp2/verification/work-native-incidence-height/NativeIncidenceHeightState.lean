import NativeIncidenceHeightProject
import NativeIncidenceHeightSelection

/-! The geometry of a relational state. Incidence reads a table once a unit is fixed. Compare the actual tables and their simultaneous correspondences separately. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

/- A state supplies incidence Q. Choosing a unit fixes the labels. -/
theorem start_reading (h : Start Q e f o) (x y z : X) :
    Build Q e f o x y z ↔ ∃ F, RowReading Q e x y F z ∧ ¬ ∃ V, Narrow Q F V := by
  have r := (start_iff.mp h).realizes
  have w := datum_returns_at r.1
  have s := w.source
  have l : Equivalent Q (Links (Build Q e f o)) :=
    fun i j => (r.2 i j).trans (datum_links r.1 i j).symm
  apply (s.height_iff.mpr w x y z).trans
  constructor
  · rintro ⟨i,u,F,t,n⟩
    obtain rfl := (s.unit_only i).mp u
    exact t.move_end l.reverse n
  rintro ⟨F,t,n⟩
  exact ⟨e,(s.unit_only e).mpr rfl,t.move_end l n⟩

theorem incidence_reading_iff :
    RealizesTable Q e f o K ↔ Start Q e f o ∧
      ∀ x y z, K x y z ↔ ∃ F, RowReading Q e x y F z ∧ ¬ ∃ V, Narrow Q F V := by
  apply start_realizes.trans
  exact ⟨fun ⟨h,a⟩ => ⟨h,fun x y z => (a x y z).trans (start_reading h x y z)⟩,
    fun ⟨h,a⟩ => ⟨h,fun x y z => (a x y z).trans (start_reading h x y z).symm⟩⟩

theorem geometry_from_incidence (h : Start Q e f o) :
    let K := fun x y z => ∃ F, RowReading Q e x y F z ∧ ¬ ∃ V, Narrow Q F V
    Equivalent Q (Links K) ∧ (∀ a, AtUnit K a ↔ a=e) ∧ IntrinsicChart K e f o ∧
    Agree K (HeightTable K) ∧ WithinHeight K ∧ FillsHeight K ∧ WholeComparison K := by
  have r := incidence_reading_iff.mpr ⟨h,fun _ _ _ => Iff.rfl⟩
  have w := datum_returns_at r.1
  have s := w.source
  have b := s.bounds_iff.mpr w
  exact ⟨fun i j => (r.2 i j).trans (datum_links r.1 i j).symm,s.unit_only,s.intrinsic_chart,
    s.height_iff.mpr w,b.1,b.2,datum_full r.1⟩

theorem geometry_normalization (h : RealizesTable Q e f o K) (t : RealizesTable Q a i k L) :
    (Agree K L ↔ e=a) ∧ (∃ D, Corresponds D K L) ∧
    (∀ D, Corresponds D K L ↔ Bridge Q Q D ∧ D e a) :=
  ⟨h.unit t,same_incidence ⟨_,_,_,h⟩ ⟨_,_,_,t⟩,fun _ => state_iff h t⟩

theorem geometry_without_unit (h : Admissible Q) :
    ∃ K L e a f i o, RealizesTable Q e f o K ∧ RealizesTable Q a i o L ∧ a ≠ e ∧
      Agree K (HeightTable K) ∧ Agree L (HeightTable L) ∧ ¬ Agree K L ∧
      ∃ D, Corresponds D K L := by
  obtain ⟨e,f,o,p⟩ := has_start.mp h
  have r := (start_iff.mp p).realizes
  obtain ⟨L,a,i,ne,d,g,_,_,n⟩ := two_fixed r.1
  have t : RealizesTable Q a i o L := ⟨d,fun x y => (r.2 x y).trans (g x y)⟩
  have u := datum_returns_at r.1
  have v := datum_returns_at d
  exact ⟨_,_,_,_,_,_,_,r,t,ne,u.source.height_iff.mpr u,v.source.height_iff.mpr v,
    n,(geometry_normalization r t).2.1⟩

theorem state_geometry_iff :
    Solution Q K ↔ Equivalent Q (Links K) ∧ (∃ e f o, OrbitSource K e f o) ∧
      Agree K (HeightTable K) := by
  constructor
  · rintro ⟨e,f,o,r⟩
    have w := datum_returns_at r.1
    exact ⟨fun x y => (r.2 x y).trans (datum_links r.1 x y).symm,
      ⟨e,f,o,w.source⟩,w.source.height_iff.mpr w⟩
  rintro ⟨a,⟨e,f,o,s⟩,b⟩
  have d := (s.height_iff.mp b).datum
  exact ⟨e,f,o,d,fun x y => (a x y).trans (datum_links d x y)⟩

theorem unmarked_geometry_iff :
    Admissible Q ↔ ∃ K, Equivalent Q (Links K) ∧
      (∃ e f o, OrbitSource K e f o) ∧ Agree K (HeightTable K) :=
  solution_iff.trans (exists_congr fun _ => state_geometry_iff)

/- The two tests below recover the scale and the shape on one and the same table. -/
theorem OrbitSource.incidence_plane (s : OrbitSource K e f o) :
    NativeIncidenceDiagram.Plane (Links K) := by
  obtain ⟨a,b,ea,eb,n⟩ := s.1.unit_neighbors s.self_read
  have ne : a ≠ b := by
    rintro rfl
    exact n (fun _ => Iff.rfl)
  exact ⟨⟨a,b,e,ne,links_swap ea,links_swap eb⟩,incidence_rectangle s.site.2.2⟩

theorem ReturnsAt.scale_only (r : ReturnsAt K e f o) (c : X) :
    (∀ x y z, K x y z → ∃ w, Times (Links K) e f c z w ∧ K x y w) ↔ c=e := by
  have p := r.source.site.2.2
  constructor
  · intro h
    have k := r.1.1 o
    obtain ⟨w,m,t⟩ := h o o e k
    have rc : Radial (Links K) e c := by
      obtain ⟨_,_,g,_⟩ := m
      exact g.1
    exact (p.incidence.rays.single (p.unit_right rc) m).trans (datum_functional r.datum _ _ _ _ t k)
  rintro rfl x y z k
  obtain ⟨b,rb,v,_⟩ := r.source.height_value x y
  have eq := datum_functional r.datum x y z b k ((r.source.height_iff.mpr r x y b).mpr v)
  exact ⟨z,p.unit_left (eq.symm ▸ rb),k⟩

theorem WholeComparison.exact_geometry (h : WholeComparison K) :
    NativeIncidenceDiagram.Plane (Links K) ∧ ∃ e f o, ReturnsAt K e f o ∧
      (∀ a, AtUnit K a ↔ a=e) ∧ (∀ a b k, ReturnsAt K a b k → k=o ∧ a=e) ∧
      (∀ c, (∀ x y z, K x y z → ∃ w, Times (Links K) e f c z w ∧ K x y w) ↔ c=e) := by
  obtain ⟨e,f,o,r⟩ := comparison_one.mp h
  exact ⟨r.source.incidence_plane,e,f,o,r,r.source.unit_only,
    fun _ _ _ v => r.source.chart_marks v.source,r.scale_only⟩

#print axioms start_reading
#print axioms incidence_reading_iff
#print axioms geometry_from_incidence
#print axioms geometry_normalization
#print axioms geometry_without_unit
#print axioms state_geometry_iff
#print axioms unmarked_geometry_iff
#print axioms OrbitSource.incidence_plane
#print axioms ReturnsAt.scale_only
#print axioms WholeComparison.exact_geometry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
