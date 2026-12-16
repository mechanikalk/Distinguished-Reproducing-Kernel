import NativeIncidenceHeightTrack

/-! Read incidence and the marked unit back from the height table.
The anchor detects exactly when the initial sum is zero, and multiplication
preserves this zero test along the height path. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)

variable {X : Type} {K : X → X → X → Prop} {e f o x y b z : X}

theorem OrbitSource.height_factor_contact (s : OrbitSource K e f o)
    (h : JointEntry K e f o x y b) : Links K x y ↔ b=o := by
  have p := s.site.2.2
  obtain ⟨a,m,rb,r⟩ := (s.height_factor _ _ _).mpr h
  have j := (axis_pairing p s.site.1.2.2.1 x y a).mp m
  have sum := (p.incidence.projective_plus p.moves e a b).mp ⟨.inl rfl,j.1,rb,r⟩
  refine (pair_hit p j).trans ((anchor_edge p.incidence p.moves s.unsigned.1 j.1).trans ?_)
  exact ⟨fun ⟨_,g,k⟩ => (p.incidence.single p.moves sum k).trans (p.pin g),
    fun eq => ⟨o,p.origin,eq ▸ sum⟩⟩

theorem OrbitSource.height_contact (s : OrbitSource K e f o)
    (h : HeightTable K x y z) : Links K x y ↔ z=o := by
  have p := s.site.2.2
  obtain ⟨b,m,run⟩ := (s.height_at _ _ _).mp h
  apply (s.height_factor_contact m).trans
  obtain ⟨_,_,rb,_⟩ := (s.height_factor _ _ _).mpr m
  obtain ⟨t,q,r⟩ := (s.product_at_height rb).mp run
  constructor
  · rintro rfl
    exact p.incidence.rays.single r (p.times_zero_right (PencilMoves.product_axis q))
  intro eq
  rcases p.split rb with zero|live
  · exact p.pin zero
  exact False.elim (p.product_nonzero (p.product_nonzero live live q) live r (eq.symm ▸ p.origin))

theorem OrbitSource.height_row (s : OrbitSource K e f o) : ConstantRow (HeightTable K) o e := by
  have p := s.site.2.2
  have re : Radial (Links K) e e := .inl rfl
  have add := (p.incidence.projective_plus p.moves e o e).mpr
    ((Seed.moves p.incidence p.moves).plus_zero re p.origin)
  intro y
  have pair : SymmetryPairing K e o y o :=
    ⟨zero_axis p.origin,fun _ _ _ _ _ _ _ =>
      ⟨fun h => (p.origin _ h).elim,fun h => (p.origin _ h).elim⟩⟩
  exact (s.height_at o y e).mpr ⟨e,(s.height_factor _ _ _).mp ⟨o,pair,add.2.2⟩,
    (s.product_at_height re).mpr ⟨e,p.unit_left re,p.unit_left re⟩⟩

/-- A constant row meeting a contact would have to meet the origin as well. -/
theorem OrbitSource.height_constant (s : OrbitSource K e f o)
    (row : ConstantRow (HeightTable K) x z) : x=o ∧ z=e := by
  have p := s.site.2.2
  have hx : Origin (Links K) x := fun t hit =>
    p.origin x (links_swap ((s.height_contact (row o)).mpr ((s.height_contact (row t)).mp hit)))
  obtain rfl := p.pin hx
  obtain ⟨_,_,_,only⟩ := s.height_value x x
  exact ⟨rfl,(only _ (row x)).trans (only _ (s.height_row x)).symm⟩

theorem OrbitSource.height_edges (s : OrbitSource K e f o) :
    Equivalent (Links K) (KernelEdges (HeightTable K)) := by
  intro x y
  constructor
  · intro hit
    obtain ⟨z,_,h,_⟩ := s.height_value x y
    exact ⟨o,e,(s.height_contact h).mp hit ▸ h,s.height_row⟩
  rintro ⟨_,_,h,row⟩
  exact (s.height_contact h).mpr (s.height_constant row).1

theorem OrbitSource.height_links (s : OrbitSource K e f o) :
    Equivalent (Links K) (Links (HeightTable K)) := by
  intro x y
  exact ⟨fun hit => .inl ((s.height_edges x y).mp hit),
    fun h => h.elim (s.height_edges x y).mpr (fun k => links_swap ((s.height_edges y x).mpr k))⟩

theorem OrbitSource.height_marks (s : OrbitSource K e f o) (x : X) :
    AtUnit (HeightTable K) x ↔ x=e := by
  have p := s.site.2.2
  constructor
  · rintro ⟨z,hz,h⟩
    have eq := p.pin ((s.height_links.origin z).mpr hz)
    subst z
    obtain ⟨_,_,_,only⟩ := s.height_value o o
    exact (only _ h).trans (only _ (s.height_row o)).symm
  rintro rfl
  exact ⟨o,(s.height_links.origin o).mp p.origin,s.height_row o⟩

#print axioms OrbitSource.height_factor_contact
#print axioms OrbitSource.height_contact
#print axioms OrbitSource.height_row
#print axioms OrbitSource.height_constant
#print axioms OrbitSource.height_edges
#print axioms OrbitSource.height_links
#print axioms OrbitSource.height_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
