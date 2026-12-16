import NativeGenerationShape
import NativeGenerationProbes

/-! Read the calibration line in the signed form coordinate. For the
reciprocal table the origin maps to itself, and on nonzero labels inversion
is its own inverse. The tests below concern only entries on this line. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Plus)
open PencilMoves (signed_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f i x y z a t u v w : X} {s : Bool}

def LineAxis (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∀ a z, Radial Q e a → K a e z → Radial Q e z

def ReadLabel (Q : X → X → Prop) (e : X) (b : Bool) (t z : X) :=
  if b then t=z else (Origin Q t ∧ Origin Q z) ∨ Projective.inverse Q e t z

def Chart (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) (b : Bool) (x t : X) :=
  ∃ a z, Radial Q e a ∧ Projective.form Q e b a e x ∧ K a e z ∧ ReadLabel Q e b t z

variable (p : ReciprocalPanel Q e f i)
include p

theorem scale_axis (test : ScaleTest Q e K s) : LineAxis Q e K := by
  intro a z ra entry
  obtain ⟨_,r,_,one⟩ := p.dual_value s a e
  exact (one z (test a z ra entry)).symm ▸ r

theorem read_reverse (v : ReadLabel Q e s t z) : ReadLabel Q e s z t := by
  cases s
  · exact Or.elim v (fun g => .inl ⟨g.2,g.1⟩)
      (fun inv => .inr ((p.inverse_iff _ _).mpr (p.drawing_comm ((p.inverse_iff _ _).mp inv))))
  · exact Eq.symm v

theorem read_value (b : Bool) (rt : Radial Q e t) : AxisValue Q e (ReadLabel Q e b t) := by
  cases b
  · exact p.reciprocal_value rt
  · exact ⟨t,rt,rfl,fun _ g => Eq.symm g⟩

theorem read_single (rz : Radial Q e z) (g : ReadLabel Q e s t z)
    (h : ReadLabel Q e s u z) : t=u := by
  obtain ⟨_,_,_,one⟩ := read_value p s rz
  exact (one _ (read_reverse p g)).trans (one _ (read_reverse p h)).symm

theorem chart_form (b : Bool) (rx : Radial Q e x) :
    ∃ a, Radial Q e a ∧ Projective.form Q e b a e x := by
  obtain ⟨_,m,h,_⟩ := p.toPanel
  obtain ⟨_,ho⟩ := h.origin
  cases b
  · obtain ⟨a,add⟩ := m.solve ho rx (c:=e) (.inl rfl)
    have ra := ((m.vertical ho).mpr add).axes.2.1
    exact ⟨a,ra,(p.form_iff _ _ _ _).mpr
      ⟨a,Direction.pair_first p (m.on_axis ra ho),m.commute ho add⟩⟩
  · obtain ⟨a,add⟩ := m.solve ho (.inl rfl) rx
    have ra := ((m.vertical ho).mpr add).axes.2.1
    exact ⟨a,ra,(p.form_iff _ _ _ _).mpr
      ⟨a,Direction.pair_first p (m.on_axis ra ho),add⟩⟩

private theorem chart_form_unique (ra : Radial Q e a) (ru : Radial Q e u)
    (g : Projective.form Q e s a e x) (k : Projective.form Q e s u e x) : a=u := by
  obtain ⟨_,m,h,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := h.origin
  obtain ⟨_,pa,ga⟩ := (p.form_iff _ _ _ _).mp g
  obtain ⟨_,pu,gu⟩ := (p.form_iff _ _ _ _).mp k
  obtain rfl := m.pairing_unique h pr pa (Direction.pair_first p (m.on_axis ra ho))
  obtain rfl := m.pairing_unique h pr pu (Direction.pair_first p (m.on_axis ru ho))
  cases s
  · exact m.cancel ho (m.commute ho ga) (m.commute ho gu)
  · exact m.cancel ho ga gu

theorem chart_line (ra : Radial Q e a) (g : Projective.form Q e s a e x) :
    Chart Q e K s x t ↔ ∃ z, K a e z ∧ ReadLabel Q e s t z := by
  constructor
  · rintro ⟨u,z,ru,h,entry,v⟩
    exact ⟨z,(chart_form_unique p ru ra h g) ▸ entry,v⟩
  · exact fun ⟨z,entry,v⟩ => ⟨a,z,ra,g,entry,v⟩

private theorem chart_dual (g : Projective.form Q e s a e x) :
    Dual Q e s a e z ↔ ∃ t, Cube Q e x t ∧ ReadLabel Q e s t z := by
  constructor
  · rintro ⟨_,h,v⟩
    obtain rfl := p.moves.form_unique p.reflection p.projection
      ((p.form_iff _ _ _ _).mp h) ((p.form_iff _ _ _ _).mp g)
    cases s
    · exact v
    · exact ⟨z,v,rfl⟩
  · rintro ⟨t,c,r⟩
    refine ⟨x,g,?_⟩
    cases s
    · exact ⟨t,c,r⟩
    · exact (show t=z from r) ▸ c

theorem chart_entries (g : ∀ x t, Chart Q e K s x t ↔ Cube Q e x t) (ra : Radial Q e a) :
    ∃ z, K a e z ∧ Dual Q e s a e z := by
  obtain ⟨_,f⟩ := p.moves.signed_exists p.reflection p.projection s a e
  have value := (p.form_iff _ _ _ _).mpr f
  obtain ⟨_,_,c,_⟩ := p.cube_value (signed_axis f)
  obtain ⟨z,k,v⟩ := (chart_line p ra value).mp ((g _ _).mpr c)
  exact ⟨z,k,(chart_dual p value).mpr ⟨_,c,v⟩⟩

theorem chart_of_scale (line : LineTotal Q e K) (test : ScaleTest Q e K s)
    (x t : X) : Chart Q e K s x t ↔ Cube Q e x t := by
  constructor
  · rintro ⟨a,z,ra,g,k,v⟩
    obtain ⟨_,c,w⟩ := (chart_dual p g).mp (test a z ra k)
    exact read_single p (scale_axis p test _ _ ra k) w v ▸ c
  · intro c
    obtain ⟨_,u,_⟩ := id c
    obtain ⟨_,_,gx,_⟩ := (p.times_iff _ _ _).mp u
    obtain ⟨a,ra,g⟩ := chart_form p s gx.1
    obtain ⟨z,k⟩ := line a ra
    obtain ⟨_,d,w⟩ := (chart_dual p g).mp (test a z ra k)
    obtain ⟨_,_,_,one⟩ := p.cube_value gx.1
    exact ⟨a,z,ra,g,k,((one _ d).trans (one _ c).symm) ▸ w⟩

theorem chart_iff (b : Bool) (axis : LineAxis Q e K) :
    (∀ x t, Chart Q e K b x t ↔ Cube Q e x t) ↔ LineTotal Q e K ∧ ScaleTest Q e K b := by
  refine ⟨fun g => ⟨fun _ ra => (chart_entries p g ra).imp fun _ k => k.1,?_⟩,
    fun ⟨line,test⟩ => chart_of_scale p line test⟩
  intro a z ra k
  obtain ⟨_,f⟩ := p.moves.signed_exists p.reflection p.projection b a e
  have value := (p.form_iff _ _ _ _).mpr f
  obtain ⟨t,_,r,_⟩ := read_value p b (axis a z ra k)
  have v := read_reverse p r
  exact (chart_dual p value).mpr ⟨t,(g _ _).mp ⟨a,z,ra,value,k,v⟩,v⟩

theorem chart_exact (b : Bool) :
    (LineAxis Q e K ∧ ∀ x t, Chart Q e K b x t ↔ Cube Q e x t) ↔
      LineTotal Q e K ∧ ScaleTest Q e K b :=
  ⟨fun ⟨axis,h⟩ => (chart_iff p b axis).mp h,
   fun ⟨line,test⟩ => ⟨scale_axis p test,chart_of_scale p line test⟩⟩

theorem chart_single_iff (b : Bool) :
    (LineSingle Q e K ∧ ∀ x t, Chart Q e K b x t ↔ Cube Q e x t) ↔
      LineTotal Q e K ∧ ScaleTest Q e K b := by
  refine ⟨fun ⟨one,g⟩ => ⟨fun _ ra => (chart_entries p g ra).imp fun _ k => k.1,?_⟩,
    fun ⟨line,test⟩ => ⟨scale_single p test,chart_of_scale p line test⟩⟩
  intro a z ra k
  obtain ⟨_,entry,v⟩ := chart_entries p g ra
  exact one _ ra _ _ entry k ▸ v

theorem chart_compact_iff :
    (∀ x t, Chart Q e K true x t ↔ Cube Q e x t) ↔
      LineTotal Q e K ∧ ScaleTest Q e K true := by
  refine ⟨fun g => ⟨fun _ ra => (chart_entries p g ra).imp fun _ k => k.1,?_⟩,
    fun ⟨line,test⟩ => chart_of_scale p line test⟩
  intro a z ra k
  obtain ⟨x,f⟩ := p.moves.signed_exists p.reflection p.projection true a e
  have value := (p.form_iff _ _ _ _).mpr f
  exact ⟨x,value,(g _ _).mp ⟨a,z,ra,value,k,rfl⟩⟩

#print axioms LineAxis
#print axioms Chart
#print axioms scale_axis
#print axioms read_reverse
#print axioms chart_entries
#print axioms chart_of_scale
#print axioms chart_iff
#print axioms chart_exact
#print axioms chart_single_iff
#print axioms chart_compact_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
