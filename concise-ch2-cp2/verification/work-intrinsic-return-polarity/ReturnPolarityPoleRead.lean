import ReturnPolarityBase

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



variable {L : X → X → X → Prop}

/-- On the reciprocal table the unique constant row reads one. A
    zero reading, a directed edge and an undirected link all test
    incidence against the opposite column, and one is preserved. -/
theorem po_pole_descend (g : gr_return Q e o M) :
    let L := Dual Q e false
    (∀ x z, ConstantRow L x z ↔ x=o ∧ z=e) ∧
    ∀ x y b, po_neg Q o y b →
      (KernelEdges L x y ↔ Q x b) ∧ (Links L x y ↔ Q x b) ∧
      (L x y o ↔ Q x b) ∧ (L x y e ↔ Dual Q e true x b e) := by
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,dz,st,_⟩ := ir_iff.mp (ex_reconstruct (gr_exact.mp g))
  have s : DistinctAxis R E := fun _ h => sep _ _ h
  have k := ir_carry_dual p s d de
  have a := sx_table st
  obtain ⟨q,anc,ab,t⟩ := datum_iff.mp a.1
  have du : Partners (Dual R E true) (Dual R E false) E F O :=
    partners_iff.mpr ⟨q,anc,ab,t,a.2.dual E false⟩
  constructor
  · intro x z
    obtain ⟨u,dx⟩ := d.left x
    obtain ⟨w,dw⟩ := d.left z
    have pin : u=O ↔ x=o :=
      ⟨fun h => (((ex_projections (gr_exact.mp g)).2.1 x).1).mp
        ((d.origin dx).mpr (h.symm ▸ a.spine.origin)),
        fun h => a.spine.pin ((d.origin dx).mp (h.symm ▸ (ex_projections (gr_exact.mp g)).1))⟩
    refine Iff.trans ?_ ((sh_const du).trans (and_congr pin (ir_carry_unit p s d de dw).symm))
    exact ir_carry_all d fun dt => k false dx dt dw
  intro x y b yb
  obtain ⟨u,dx⟩ := d.left x
  obtain ⟨v,dy⟩ := d.left y
  obtain ⟨l,db⟩ := d.left b
  obtain ⟨r,eq,_⟩ := sx_dual st
  have h := (ir_carry_sum d dy db dz).mp yb
  have h' := (ir_carry_sum (ex_equiv eq) (Eq.refl v) (Eq.refl l) (Eq.refl O)).mp h
  have hit := (eq u l).symm.trans (d.edge dx db).symm
  have t' := r.spine
  have zero : FlipLabel (Links (Dual R E true)) E O O := .inl ⟨t'.origin,t'.origin⟩
  have unit : FlipLabel (Links (Dual R E true)) E E E :=
    .inr ((t'.incidence.projective_times t'.moves _ _ _).mpr (t'.unit_left (.inl rfl)))
  exact ⟨(ir_edges_map d (k false) dx dy).trans ((sh_direct du h' u).trans hit),
    (ir_links_map d (k false) dx dy).trans ((sh_col du h' u).trans hit),
    (k false dx dy dz).trans ((sh_fix du h' u zero).trans ((compact_link r).trans hit)),
    (k false dx dy de).trans ((sh_fix du h' u unit).trans (k true dx db de).symm)⟩

#print axioms po_pole_descend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
