import ReturnIntersectionDatum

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

variable {α β γ : Subtype (idc_core Q e f o)}

theorem ix_grid_iff (h : rf_law Q e o) (s : Start Q e f o) :
    Grid (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ α β γ ↔
    Grid Q e f α.val β.val γ.val := by
  refine ⟨ix_grid h s,?_⟩
  intro g
  have p := s.1.spine
  obtain ⟨a,b,l⟩ := (ix_spine h s).cover γ
  obtain ⟨i,j⟩ := p.incidence.coords p.moves (ix_grid h s l) g (fun _ => Iff.rfl)
  exact (Subtype.ext i : a=α) ▸ (Subtype.ext j : b=β) ▸ l

theorem ix_star (h : rf_law Q e o) (s : Start Q e f o) :
    Adjoint (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ α β ↔
      Adjoint Q e f α.val β.val := by
  have q := ix_spine h s
  have push {b} (t : Adjoint (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩
      ⟨f,ix_upright s⟩ α b) : Adjoint Q e f α.val b.val := by
    obtain ⟨r,k,g,j⟩ := t
    have nk : ¬ Origin Q k.val := by
      intro z
      have v := ix_grid h s g
      exact s.1.spine.live (link (fun i _ => ⟨fun l => (s.1.spine.origin _ l).elim,
        fun l => (z i l).elim⟩) (flip v.2.2.1))
    exact ⟨(ix_radial h s).mp r,k.val,ix_grid h s g,(ix_same h s nk).mp j⟩
  refine ⟨push,?_⟩
  intro t
  obtain ⟨b,w⟩ := adjoint_exists q (ix_down (y:=α) t.radial)
  exact (Subtype.ext (adjoint_unique s.1.spine (push w) t) : b=β) ▸ w

/-- The comparison used for the tables is the graph of literal inclusion
    on radial labels. No comparison between different models is used. -/
def ix_axis (Q : X → X → Prop) (e f o : X) (a : Subtype (idc_core Q e f o)) (b : X) :=
  a.val=b ∧ Radial Q e b

theorem ix_comparison (h : rf_law Q e o) (s : Start Q e f o) :
    gp_axis (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩
      Q e f (ix_axis Q e f o) := by
  refine ⟨⟨?_,fun x r => ⟨x.val,rfl,(ix_radial h s).mp r⟩,fun _ t => t,?_,?_⟩,
    fun t => t.2,?_,⟨rfl,.inl rfl⟩,fun a b => a.1.symm.trans b.1,
    fun a b => Subtype.ext (a.1.trans b.1.symm)⟩
  · rintro a _ ⟨rfl,r⟩
    exact ⟨ix_down r,a,rfl,r⟩
  · rintro _ _ _ _ _ _ ⟨rfl,_⟩ ⟨rfl,_⟩ ⟨rfl,_⟩
    exact ix_plus h s
  · rintro _ _ _ _ _ _ ⟨rfl,_⟩ ⟨rfl,_⟩ ⟨rfl,_⟩
    exact ix_times h s
  rintro _ _ _ _ ⟨rfl,_⟩ ⟨rfl,_⟩
  exact ix_star h s

theorem ix_solution (h : rf_law Q e o) (s : Start Q e f o) :
    rf_solution (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩
      (idc_table (Dual Q e true) (idc_core Q e f o))
      (idc_table (Dual Q e false) (idc_core Q e f o)) := by
  apply idc_grid (ix_law h s) (ix_start h s) s (ix_comparison h s)
  intro y
  constructor
  · intro v
    let z : Subtype (idc_core Q e f o) := ⟨y,v⟩
    obtain ⟨a,b,g⟩ := (ix_spine h s).cover z
    have k := ix_grid h s g
    exact ⟨z,a,b,a.val,b.val,g,k,⟨rfl,k.1⟩,⟨rfl,k.2.1⟩⟩
  rintro ⟨_,a,b,_,_,_,k,⟨rfl,_⟩,⟨rfl,_⟩⟩
  exact (idc_closed Q e f o).2.2.2.2.2.2 a.property b.property k

/-- The construction is idempotent at its induced marks. -/
theorem ix_again (h : rf_law Q e o) (s : Start Q e f o) (x : Subtype (idc_core Q e f o)) :
    idc_core (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ ⟨o,ix_origin s⟩ x := by
  intro W w
  have cl := idc_closed Q e f o
  let V := fun a => ∃ u : idc_core Q e f o a, W ⟨a,u⟩
  suffices v : gp_closed Q e f o V from (x.property V v).elim (fun _ b => b)
  refine ⟨⟨_,w.1⟩,?_,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ ⟨a,A⟩ ⟨b,B⟩ t
    exact ⟨cl.2.1 a b t,w.2.1 A B ((ix_plus h s).mpr t)⟩
  · rintro _ _ ⟨a,A⟩ t
    exact ⟨cl.2.2.1 a t,w.2.2.1 A ((ix_plus h s).mpr t)⟩
  · rintro _ _ _ ⟨a,A⟩ ⟨b,B⟩ t
    exact ⟨cl.2.2.2.1 a b t,w.2.2.2.1 A B ((ix_times h s).mpr t)⟩
  · rintro _ _ ⟨a,A⟩ t
    exact ⟨cl.2.2.2.2.1 a t,w.2.2.2.2.1 A ((ix_times h s).mpr t)⟩
  · rintro _ _ ⟨a,A⟩ t
    exact ⟨cl.2.2.2.2.2.1 a t,w.2.2.2.2.2.1 A ((ix_times h s).mpr t)⟩
  rintro _ _ _ ⟨a,A⟩ ⟨b,B⟩ t
  exact ⟨cl.2.2.2.2.2.2 a b t,w.2.2.2.2.2.2 A B ((ix_grid_iff h s).mpr t)⟩

#print axioms ix_grid_iff
#print axioms ix_star
#print axioms ix_axis
#print axioms ix_comparison
#print axioms ix_solution
#print axioms ix_again
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
