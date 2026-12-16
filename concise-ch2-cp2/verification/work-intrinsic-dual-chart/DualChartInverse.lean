import DualChartWeight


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

theorem dc_onto (r : ReturnsAt K e f o) (hist : script_sign_history K)
    (iu : UnitInterior (Links K) u) : ∃ x, dc_map (Links K) e x u := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨t,⟨b,uu,bt⟩,st,nt⟩ := (unit_interior_iff p anc u).mp iu
  obtain ⟨w,_,nw,tw,wt,_⟩ := p.two_sided_inverse (norm_square_fixed p st).1 nt
  have sw := square_inverse p (unit_central ab) st tw
  have heat := (positive_ladder_iff r).mp ((positive_joint_iff r).mp
    ((script_sign_history_iff r).mp hist)).2
  obtain ⟨a,sa,aa⟩ := ordered_heat_roots r (fun x _ => heat x) w sw
  have na := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr aa) nw).1
  obtain ⟨_,link⟩ := script_sign_linked_scale r (norm_square_fixed p sa).1 na
  obtain ⟨x,sx⟩ := link.1.1 u
  exact ⟨x,a,(dc_weight_root r sx uu).mpr ((dc_weight_iff r).mpr
    ⟨sa,w,t,aa,(p.incidence.projective_plus p.moves _ _ _).mp bt,wt⟩),sx⟩

theorem dc_sym (x y : X) : Links K x y → Links K y x :=
  fun h => h.elim Or.inr Or.inl

theorem dc_rows (sym : ∀ x y, Q x y → Q y x) : Bridge Q Q (SameRow Q) := by
  have refl : ∀ x, ∃ y, SameRow Q x y := fun x => ⟨x,fun _ => Iff.rfl⟩
  refine ⟨refl,fun x => ⟨x,fun _ => Iff.rfl⟩,?_⟩
  intro x y u v xu yv
  exact ⟨fun xy => sym _ _ ((yv _).mp (sym _ _ ((xu _).mp xy))),
    fun uv => sym _ _ ((yv _).mpr (sym _ _ ((xu _).mpr uv)))⟩

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {E F O A B C J L P U V W : Y}

theorem dc_map_bridge (p : DistinctAxis Q e) (s : DistinctAxis R E)
    (d : Bridge Q R G) (de : G e E) (dx : G x A) (du : G u U) :
    dc_map Q e x u ↔ dc_map R E A U := by
  refine ir_carry_exists d fun da => and_congr ?_ (ir_carry_scale p s d de da du dx)
  refine and_congr (ir_carry_exists d fun dz => ir_carry_pairing p s d de dz dz da) ?_
  exact ir_carry_exists d fun dh => and_congr (ir_carry_form p s d de true dx dx dh)
    (ir_carry_times p s d de da da dh)

/-- Both directions are single valued on full incidence rows. -/
theorem dc_unique (r : ReturnsAt K e f o)
    (g : dc_map (Links K) e x u) (j : dc_map (Links K) e y v) :
    SameRow (Links K) x y ↔ SameRow (Links K) u v := by
  have ax : DistinctAxis (Links K) e := fun h t => r.spine.axis h t
  have d := dc_rows (dc_sym (K:=K))
  have refl : ∀ x, SameRow (Links K) x x := fun _ _ => Iff.rfl
  constructor
  · intro xy
    obtain ⟨a,ra,su⟩ := (dc_map_bridge ax ax d (refl e) xy (refl u)).mp g
    obtain ⟨b,rb,sv⟩ := j
    obtain rfl := dc_root_unique r ra rb
    obtain ⟨_,link⟩ := script_sign_linked_scale r su.1 (dc_root_live r ra).2
    intro t
    obtain ⟨_,tt⟩ := link.2.1.1 t
    exact (link.link su tt).trans (link.link sv tt).symm
  intro uv
  obtain ⟨a,ra,sx⟩ := (dc_map_bridge ax ax d (refl e) (refl x) uv).mp g
  obtain ⟨b,rb,sy⟩ := j
  obtain ⟨_,_,vv,_⟩ := pair_value r.spine v v
  obtain rfl := dc_weight_unique r ((dc_weight_root r sx vv).mp ra)
    ((dc_weight_root r sy vv).mp rb)
  obtain ⟨_,link⟩ := script_sign_linked_scale r sx.1 (dc_root_live r ra).2
  exact sc_row (sc_pair_of (fun _ _ => Iff.rfl) link) sx sy

#print axioms dc_onto
#print axioms dc_sym
#print axioms dc_rows
#print axioms dc_map_bridge
#print axioms dc_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
