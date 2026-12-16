import StateFixed


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- The first round from the silent point only adds the returned unit. -/
theorem st_start (r : ReturnsAt K e f o) (x : X) :
    st_step K (fun t => t=o) x ↔ x=o ∨ x=e := by
  constructor
  · rintro ((h|⟨i,j,rfl,rfl,k⟩)|⟨i,j,_,rfl,n,_⟩)
    · exact .inl h
    · exact .inr (datum_functional r.datum _ _ _ _ k (r.1.1 _))
    exact (n r.spine.origin).elim
  rintro (h|h)
  · exact st_old h
  exact .inl (.inr ⟨o,o,rfl,rfl,h.symm ▸ r.1.1 o⟩)

/-- A transverse point incident with the unit. Its response cannot be
    copied from either the origin or the unit at that anchor. -/
theorem st_missed (r : ReturnsAt K e f o) :
    ∃ t, Links K t e ∧ ¬ Radial (Links K) e t ∧ ¬ st_step K (fun z => z=o ∨ z=e) t := by
  have p := r.spine
  obtain ⟨x,d,xd,_,de,_⟩ := pp_pole r
  have rd := lg_radial r.2 xd
  obtain ⟨t,g⟩ := p.incidence.make p.moves rd (show Radial (Links K) e e from .inl rfl)
  have te := pair_grid p g (p.row_zero (show Radial (Links K) e e from .inl rfl))
    (adjoint_unit p) (adjoint_zero p) (p.unit_right rd)
    (p.times_zero_right g.2.1) ((Seed.moves p.incidence p.moves).plus_zero rd p.origin)
  have edge := (pr_edge ((probe_equal p (p.unit_pair rd) te).mpr rfl)).mp ((compact_link r).mp de)
  have nr : ¬ Radial (Links K) e t := by
    intro rt
    have eq := p.height g (p.row_zero rt) (fun _ => Iff.rfl)
    exact r.active (eq.symm ▸ p.origin)
  refine ⟨t,edge,nr,?_⟩
  rintro ((s|⟨_,_,_,_,k⟩)|⟨a,y,sa,sy,ny,s,_⟩)
  · rcases s with h|h
    · exact nr (h.symm ▸ zero_axis p.origin)
    exact nr (h.symm ▸ (show Radial (Links K) e e from .inl rfl))
  · exact nr (lg_radial r.2 k)
  rcases sy with h|h
  · exact ny (h.symm ▸ p.origin)
  subst y
  have ae := (pr_edge s).mpr edge
  rcases sa with h|h
  · exact p.origin e (h ▸ ae)
  have ee : Links K e e := h ▸ ae
  exact (Temperature.diagonal r ((compact_link r).mpr ee)).2.2 p.origin

theorem st_sharp (r : ReturnsAt K e f o) :
    ∃ x, ¬ st_step K (st_step K (fun t => t=o)) x ∧
      st_step K (st_step K (st_step K (fun t => t=o))) x := by
  obtain ⟨x,_,_,bad⟩ := st_missed r
  refine ⟨x,?_,st_three (S:=fun t => t=o) (datum_full r.datum) ⟨o,rfl⟩ x⟩
  intro h
  apply bad
  rcases h with (s|⟨i,j,hi,hj,k⟩)|⟨i,j,hi,hj,k⟩
  · exact st_old ((st_start r x).mp s)
  · exact .inl (.inr ⟨i,j,(st_start r i).mp hi,(st_start r j).mp hj,k⟩)
  exact .inr ⟨i,j,(st_start r i).mp hi,(st_start r j).mp hj,k⟩

#print axioms st_start
#print axioms st_missed
#print axioms st_sharp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
