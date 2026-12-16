import OrbitRiseThermal
import AxisPair

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitGrowth
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}


open ReversalAxis Release
variable {S : X → Prop} {n l : Nat} {d' u' v' x' y' : X}

/-- Inspect just two retained rows. If the multiplier of a third
    image were fixed, it would have square one and be one of the signs. -/
theorem third (r : ReturnsAt K e f o) (g : Corresponds D K K)
    (fy : D f y) (edge : Links K y f) (m : Corresponds M K K)
    (fx : M f x) (fresh : ¬ SameRow (Links K) x f) (other : ¬ SameRow (Links K) x y) :
    ∃ b u, Adjoint (Links K) e f b u ∧ b≠u := by
  obtain ⟨p,anc,_,_⟩ := Release.geometry r
  have op := Seed.moves p.incidence p.moves
  obtain ⟨c,_,gy⟩ := rotation_image r g fy
  have neg := (transverse_edge p anc gy).mp edge
  obtain ⟨b,⟨u,hb,sq⟩,gx⟩ := rotation_image r m fx
  refine ⟨b,u,hb,?_⟩
  rintro rfl
  have gf := p.incidence.mark p.origin
  obtain ⟨v,add⟩ := op.sum_exists p.origin (.inl rfl) hb.radial
  obtain ⟨_,bv⟩ := p.product hb.radial add.1
  have eq := op.single p.origin (p.left_dist add (p.unit_right hb.radial) sq bv) (op.commute p.origin add)
  rw [eq] at bv
  rcases p.split add.1 with z|nz
  · obtain rfl := p.pin z
    obtain rfl := op.cancel p.origin add neg
    exact other (p.labels gx gy)
  obtain rfl := p.cancel_right nz bv (p.unit_left add.1)
  exact fresh (p.labels gx gf)

/-- In the absence of a moving scalar, every image under the larger
    simultaneous symmetry action belongs to one of two distinct rows.
    The opposite row is attained even with exact labels. -/
theorem two_only (r : ReturnsAt K e f o)
    (fixed : ¬ ∃ b u, Adjoint (Links K) e f b u ∧ b≠u) :
    ∃ D y, Corresponds D K K ∧ Transport K D ∧ D f y ∧ Links K y f ∧
      ¬ SameRow (Links K) y f ∧ ∀ M x, Corresponds M K K → M f x →
        SameRow (Links K) x f ∨ SameRow (Links K) x y := by
  obtain ⟨D,y,g,t,fy,edge⟩ := opposite_target r
  obtain ⟨p,anc,_⟩ := Release.geometry r
  refine ⟨D,y,g,t,fy,edge,fun h => Polar.clean p anc f ((h f).mp edge),?_⟩
  intro M x m fx
  rcases row_dec p x f with same|ne
  · exact .inl same
  rcases row_dec p x y with same|diff
  · exact .inr same
  exact False.elim (fixed (third r g fy edge m fx ne diff))

theorem grows_iff (r : ReturnsAt K e f o) :
    (∀ S : X → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
       M f x ∧ ∀ w, S w → ¬ SameRow (Links K) x w) ↔
    ∃ b u, Adjoint (Links K) e f b u ∧ b≠u := by
  constructor
  · intro grow
    obtain ⟨D,y,g,_,fy,edge⟩ := opposite_target r
    obtain ⟨M,x,m,_,fx,fresh⟩ := grow _ (Release.insert y (Release.single f))
    exact third r g fy edge m fx (fresh f (.inl rfl)) (fresh y (.inr rfl))
  rintro ⟨b,u,h,ne⟩ S fs
  obtain ⟨_,_,_,_,_,_,z,_,_,_,_,_,_,_,_,_,_,_,_,g,t,fz,fresh⟩ :=
    thermal_escape r h ne (Cycle.plane_move r.spine).2 fs 0
  exact ⟨_,z,g,t,fz,fresh⟩

/-- At every point the alternative is precise. If an asymmetric
    scalar exists, only the radial axis has finite orbits. -/
theorem point_iff (r : ReturnsAt K e f o) (ad : Adjoint (Links K) e f x y) (ne : x≠y) :
    (∀ S : X → Prop, Release.Batch S → ∃ M z, Corresponds M K K ∧ Transport K M ∧
       M a z ∧ ∀ w, S w → ¬ SameRow (Links K) z w) ↔ ¬ Radial (Links K) e a := by
  constructor
  · intro grow ra
    obtain ⟨_,z,g,t,az,fresh⟩ := grow _ (Release.single a)
    obtain rfl := SymmetryTest.fixed_of_radial r ra g t az
    exact fresh a rfl (fun _ => Iff.rfl)
  intro nr S fs
  obtain ⟨_,_,_,_,_,_,z,_,_,_,_,_,_,_,_,_,_,_,_,g,t,az,fresh⟩ :=
    thermal_escape r ad ne nr fs 0
  exact ⟨_,z,g,t,az,fresh⟩

/-- A single extra image of f under *simultaneous* symmetry suffices for
    unlimited growth under motions preserving the comparison labels. -/
theorem third_iff (r : ReturnsAt K e f o) (g : Corresponds D K K)
    (fy : D f y) (edge : Links K y f) :
    (∃ M x, Corresponds M K K ∧ M f x ∧ ¬ SameRow (Links K) x f ∧ ¬ SameRow (Links K) x y) ↔
    (∀ S : X → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
       M f x ∧ ∀ w, S w → ¬ SameRow (Links K) x w) := by
  constructor
  · rintro ⟨M,x,m,fx,h,k⟩
    exact (grows_iff r).mpr (third r g fy edge m fx h k)
  intro grow
  obtain ⟨M,x,m,_,fx,fresh⟩ := grow _ (Release.insert y (Release.single f))
  exact ⟨M,x,m,fx,fresh f (.inl rfl),fresh y (.inr rfl)⟩

#print axioms third
#print axioms two_only
#print axioms grows_iff
#print axioms point_iff
#print axioms third_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitGrowth
