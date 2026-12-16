import ReturnInducedLeast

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
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}

theorem idc_pole_chart (s : Start Q e f o) (x y : X) :
    Dual Q e false x y o ↔ Links (Dual Q e false) x y := by
  have a := sx_table s
  obtain ⟨q,anc,ab,t⟩ := datum_iff.mp a.1
  have du : Partners (Dual Q e true) (Dual Q e false) e f o :=
    partners_iff.mpr ⟨q,anc,ab,t,a.2.dual e false⟩
  have r := (sx_dual s).1
  have z := r.spine.origin
  obtain ⟨_,yb⟩ := (negate_bridge r.spine).left y
  exact (sh_fix du yb x (.inl ⟨z,z⟩)).trans
    ((compact_link r).trans (sh_col du yb x).symm)

theorem idc_pole (h : rf_solution Q e K L) (z : Origin (Links K) o) (x y : X) :
    L x y o ↔ Links L x y := by
  obtain ⟨Y,R,E,F,O,u⟩ := cx_source h
  obtain ⟨G,d,_,_,l,_⟩ := gp_frame h u
  obtain ⟨i,xi⟩ := d.left x
  obtain ⟨j,yj⟩ := d.left y
  obtain ⟨t,ot⟩ := d.left o
  have eq := u.2.1.1.spine.pin ((d.origin ot).mp z)
  subst t
  exact (l xi yj ot).trans ((idc_pole_chart u.2.1 i j).trans
    (ir_links_map d @l xi yj).symm)

/-- Computing links internally cannot add a spurious constant row or lose
a reciprocal pole, even though the outside quantifiers have disappeared. -/
theorem idc_links (s : Start Q e f o) (k : rf_solution R E C D')
    (c : gp_copy Q e C D' E T) (d : Bridge Q (idc_rel (Links C) V) (idc_trace T V))
    (zero : ∃ a, T o a ∧ Origin (Links C) a) :
    Equivalent (idc_rel (Links C) V) (Links (idc_table C V)) ∧
    Equivalent (idc_rel (Links D') V) (Links (idc_table D' V)) := by
  have tc : ir_carry T (Dual Q e true) C := c.2.2.2.1
  have td : ir_carry T (Dual Q e false) D' := c.2.2.2.2.1
  have u : ir_carry (idc_trace T V) (Dual Q e true) (idc_table C V) :=
    fun i j l => tc i j l
  have v : ir_carry (idc_trace T V) (Dual Q e false) (idc_table D' V) :=
    fun i j l => td i j l
  obtain ⟨a,oa,z⟩ := zero
  constructor
  · intro x y
    obtain ⟨i,ix⟩ := d.right x
    obtain ⟨j,jy⟩ := d.right y
    exact (d.edge ix jy).symm.trans (((sx_dual s).2.1 i j).trans (ir_links_map d u ix jy))
  intro x y
  obtain ⟨i,ix⟩ := d.right x
  obtain ⟨j,jy⟩ := d.right y
  exact (idc_pole k z x.val y.val).symm.trans ((td ix jy oa).symm.trans
    ((idc_pole_chart s i j).trans (ir_links_map d v ix jy)))

#print axioms idc_pole_chart
#print axioms idc_pole
#print axioms idc_links
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
