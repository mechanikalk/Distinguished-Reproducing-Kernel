import RadialGrowthInverse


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

theorem rg_view (h : ir_table K) :
    ∃ (e o : X) (Y : Type) (L : Y → Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      ConstantRow K o e ∧ Origin (Links K) o ∧
      (∀ x z, ConstantRow K x z → z=e) ∧
      Bridge (Links K) (Links L) G ∧ G e E ∧ G o O ∧ ir_carry G K L ∧
      DistinctAxis (Links K) e ∧ DistinctAxis (Links L) E ∧
      ReturnsAt L E F O ∧ script_sign_history L := by
  obtain ⟨e,o,g,c,eq⟩ := h
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,ho,st,rep⟩ := ir_iff.mp ⟨g,c⟩
  obtain ⟨r,v,_⟩ := sx_dual st
  have s : DistinctAxis R E := fun _ h => sep _ _ h
  have k : ir_carry G K (Dual R E true) := fun dx dy dz =>
    (eq _ _ _).trans (ir_carry_dual p s d de true dx dy dz)
  have b : Bridge (Links K) (Links (Dual R E true)) G :=
    ⟨d.left,d.right,ir_links_map d k⟩
  obtain ⟨_,row,unit,_⟩ := ir_mark g c
  refine ⟨e,o,Y,_,G,E,F,O,fun x => (eq o x e).mpr (row x),g.2.1,
    fun x z cc => unit x z (fun t => (eq x t z).mp (cc t)),b,de,ho,k,p,?_,r,?_⟩
  · intro x y _ l
    exact sep _ _ fun z => (v y z).trans ((l z).trans (v x z).symm)
  exact (pp_exact.mp ((cl_return r).mp (sx_solution st rep))).2

theorem rg_radial (h : ir_table K) :
    (∀ x, Range.Precedes K x x) ∧
    (∀ x y z, Range.Precedes K x y → Range.Precedes K y z → Range.Precedes K x z) ∧
    (∀ x a, K x x a → Range.Precedes K x a ∧ ¬ Range.Precedes K a x) ∧
    (∀ x, Origin (Links K) x ↔ ∀ y, Range.Precedes K x y) ∧
    (∀ x, ¬ Origin (Links K) x → ∃ y, Links K x y) := by
  obtain ⟨_,_,Y,L,G,E,F,O,_,_,_,d,_,_,k,_,_,r,_⟩ := rg_view h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨u,dx⟩ := d.left x
    exact (ir_precedes_map d k dx dx).mpr (Range.reflexive r u)
  · intro x y z xy yz
    obtain ⟨_,dx⟩ := d.left x
    obtain ⟨_,dy⟩ := d.left y
    obtain ⟨_,dz⟩ := d.left z
    exact (ir_precedes_map d k dx dz).mpr
      (Range.chain r ((ir_precedes_map d k dx dy).mp xy) ((ir_precedes_map d k dy dz).mp yz))
  · intro x a row
    obtain ⟨_,dx⟩ := d.left x
    obtain ⟨_,da⟩ := d.left a
    exact (and_congr (ir_precedes_map d k dx da) (not_congr (ir_precedes_map d k da dx))).mpr
      (Range.inflation r ((k dx dx da).mp row))
  · intro x
    obtain ⟨_,dx⟩ := d.left x
    exact (d.origin dx).trans ((Range.least r).symm.trans
      (ir_carry_all d fun dy => ir_precedes_map d k dx dy).symm)
  intro x nx
  obtain ⟨_,dx⟩ := d.left x
  obtain ⟨u,t⟩ := rg_neighbour r (fun z => nx ((d.origin dx).mpr z))
  obtain ⟨y,dy⟩ := d.right u
  exact ⟨y,(d.edge dx dy).mpr t⟩

#print axioms rg_view
#print axioms rg_radial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
