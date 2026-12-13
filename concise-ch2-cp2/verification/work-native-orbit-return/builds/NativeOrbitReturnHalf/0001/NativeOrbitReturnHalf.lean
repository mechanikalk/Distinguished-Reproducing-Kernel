import NativeOrbitReturnOrigin
import NativeOrbitReturnMotion

/-! The half turn acts on both slots of an exact return and moves an incidence row. The still rows and simultaneous fixed points each recover the origin. -/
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

theorem ReturnsAt.pairedMotion (r : ReturnsAt K e f o) : PairedMotion K := by
  have p := r.spine
  have h := half_turn p
  have zero := (half_iff p o o).mpr ((sum_laws p).reversible.zero p.origin o).1
  have line : LineMotion (Links K) (HalfTurn (Links K)) :=
    ⟨h.1.total,h.1.onto,fun t => total_aligned p h.1 zero t⟩
  have read := datum_read r.datum
  have keep {x y u v : X} (a : HalfTurn (Links K) x u) (b : HalfTurn (Links K) y v)
      (z : X) : K x y z ↔ K u v z := by
    obtain ⟨_,_,g,_⟩ := pair_value p x y
    have j := (negate_pairing p ((half_iff p _ _).mp a) ((half_iff p _ _).mp b) _).mp g
    have eq := total_read_probes (Links K) K e f o x y u v ((probe_equal p g j).mpr rfl) z
    exact (read x y z).trans (eq.trans (read u v z).symm)
  have pair : LinkedPair K (HalfTurn (Links K)) (HalfTurn (Links K)) :=
    ⟨line,line,fun a b z => ⟨keep a b z,keep b a z⟩⟩
  exact fun still => h.2.2.2 (fun x y t => still x y ⟨_,_,pair,t⟩)

theorem ReturnsAt.still_iff (r : ReturnsAt K e f o) (x : X) : RowStill K x ↔ x=o := by
  obtain ⟨axis,a,_⟩ := r.1.2.2
  have ho := orbit_static axis.1 a (motion_breaks_all r.pairedMotion) r.1.1
  exact ⟨orbit_only_still axis.1 (orbit_moves_unit axis.1 a r.pairedMotion ho),fun eq => eq.symm ▸ ho⟩

theorem ReturnsAt.centre_iff (r : ReturnsAt K e f o) (x : X) : TableCentre K x ↔ x=o := by
  obtain ⟨live,m,g⟩ := orbit_equation_iff.mp r
  have s := g.productive.mp live
  obtain ⟨ne,_,axis,a,w⟩ := m
  exact ⟨g.fixed_unique s ne axis a w,fun eq _ d => eq.symm ▸ r.spine.bridge_pin (Transport.links d)⟩

#print axioms ReturnsAt.pairedMotion
#print axioms ReturnsAt.still_iff
#print axioms ReturnsAt.centre_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
