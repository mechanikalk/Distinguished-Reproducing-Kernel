import NativePairedActionsGround

/-! The vanishing of a scan detects incidence. A constant row cannot meet any point, since it also contains the value measured against the origin. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

theorem scan_zero (p : Spine Q e f o) (a : Anchor Q e) (s : Scan Q e x y z) :
    Origin Q z ↔ Q x y := by
  obtain ⟨t,rt,g,_⟩ := pair_value p x y
  have edge := (pair_hit p g).trans (anchor_edge p.incidence p.moves a rt)
  constructor
  · intro hz
    obtain ⟨h,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) rt
    refine edge.mpr ⟨h,?_,sum⟩
    obtain ⟨_,sq⟩ := p.product sum.1 sum.1
    obtain ⟨_,cu⟩ := p.product (product_axis sq) sum.1
    have eq := (scan_value p g sum sq cu).mp s
    exact (p.split sum.1).resolve_right fun n =>
      p.product_nonzero (p.product_nonzero n n sq) n cu (eq ▸ hz)
  · intro hit
    obtain ⟨_,ho,sum⟩ := edge.mp hit
    obtain rfl := p.pin ho
    have oo := p.times_zero_right (zero_axis p.origin)
    exact ((scan_value p g sum oo oo).mp s).symm ▸ p.origin

theorem scan_constant (p : Spine Q e f o) (a : Anchor Q e) (x z : X) :
    ConstantRow (Scan Q e) x z ↔ Origin Q x ∧ z=e := by
  constructor
  · intro row
    have hx : Origin Q x := fun y hit => p.origin x (p.symmetric
      ((scan_zero p a (row o)).mp ((scan_zero p a (row y)).mpr hit)))
    have eq := p.pin hx
    subst x
    obtain ⟨_,_,_,only⟩ := scan_total p o e
    exact ⟨p.origin,(only z (row e)).trans (only e (scan_row p e)).symm⟩
  · rintro ⟨hx,rfl⟩
    exact (p.pin hx).symm ▸ scan_row p

theorem scan_edges (p : Spine Q e f o) (a : Anchor Q e) :
    Equivalent Q (KernelEdges (Scan Q e)) := by
  intro x y
  constructor
  · intro hit
    obtain ⟨z,_,s,_⟩ := scan_total p x y
    exact ⟨z,e,s,(scan_constant p a z e).mpr ⟨(scan_zero p a s).mpr hit,rfl⟩⟩
  · rintro ⟨z,t,s,row⟩
    exact (scan_zero p a s).mp ((scan_constant p a z t).mp row).1

#print axioms scan_zero
#print axioms scan_constant
#print axioms scan_edges
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
