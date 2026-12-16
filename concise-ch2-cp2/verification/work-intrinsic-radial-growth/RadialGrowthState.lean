import RadialGrowthOrigin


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

variable {S : X → Prop}

/-- Every radially closed, nonempty fixed state which realizes the
    same law on its own is the entire state. Even an image with duplicate
    names and only forward preservation of comparisons suffices. -/
theorem rg_onto {Y : Type} {L : Y → Y → Y → Prop} (h : ir_table K) (l : ir_table L)
    (i : Y → X) (keep : ∀ u v w, L u v w → K (i u) (i v) (i w))
    (v : Range.Fixed K S) (im : ∀ x, S x ↔ ∃ y, i y=x) :
    ∀ x, S x := by
  obtain ⟨_,o,_,_,_,_,_,_,_,ho,_⟩ := rg_view h
  obtain ⟨⟨a,sa⟩,down,_⟩ := (rg_fixed h).mp v
  have so := down _ _ sa (((rg_radial h).2.2.2.1 o).mp ho a)
  obtain ⟨p,hp⟩ := (im o).mp so
  have z : Origin (Links K) (i p) := hp.symm ▸ ho
  apply (rg_contact h v).mp
  rintro x sx ⟨y,xy⟩
  obtain ⟨u,rfl⟩ := (im x).mp sx
  have nz : ¬ Origin (Links L) u := fun b => rg_send_zero h l i keep z b y xy
  obtain ⟨w,e⟩ := (rg_radial l).2.2.2.2 u nz
  exact ⟨i w,(im _).mpr ⟨w,rfl⟩,rg_send_edge h i keep z e⟩

def rg_part (K : X → X → X → Prop) (S : X → Prop) (x y z : Subtype S) :=
  K x.val y.val z.val

theorem rg_restrict (h : ir_table K) (v : Range.Fixed K S)
    (law : ir_table (rg_part K S)) : ∀ x, S x := by
  apply rg_onto h law Subtype.val (fun _ _ _ k => k) v
  intro x
  exact ⟨fun sx => ⟨⟨x,sx⟩,rfl⟩,fun ⟨u,eq⟩ => eq ▸ u.property⟩

theorem rg_whole (h : ir_table K) (full : ∀ x, S x) : ir_table (rg_part K S) := by
  obtain ⟨e,o,g,c,eq⟩ := h
  let G := fun (x : X) (u : Subtype S) => x=u.val
  have k : ir_carry G K (rg_part K S) := by
    intro x y z u v w dx dy dz
    exact dx ▸ dy ▸ dz ▸ Iff.rfl
  have d : Bridge (Links K) (Links K) Eq := by
    refine ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,?_⟩
    rintro x y u v rfl rfl
    exact Iff.rfl
  have b : Bridge (Links K) (fun u v : Subtype S => Links K u.val v.val) G := by
    refine ⟨fun x => ⟨⟨x,full x⟩,rfl⟩,fun a => ⟨a.val,rfl⟩,?_⟩
    intro x y u v dx dy
    exact d.edge dx dy
  have a : Bridge (Links K) (Links (rg_part K S)) G := ⟨b.left,b.right,ir_links_map b k⟩
  let E : Subtype S := ⟨e,full e⟩
  let O : Subtype S := ⟨o,full o⟩
  have de : G e E := rfl
  have do' : G o O := rfl
  have p : DistinctAxis (Links K) e := ir_distinct g (ir_shorten g c).2
  have s : DistinctAxis (Links (rg_part K S)) E := by
    intro u v ru same
    have du : G u.val u := rfl
    have dv : G v.val v := rfl
    have rx := ir_carry_push_radial p a.flip de du ru
    have ve := p rx ((ir_push_row a dv du).mpr same)
    cases v
    cases u
    cases ve
    rfl
  refine ⟨E,O,ir_base_map a de do' g,ir_cycle_map a de do' s g c,?_⟩
  intro u v w
  exact (eq u.val v.val w.val).trans (ir_carry_dual p s a de true rfl rfl rfl)

theorem rg_exact (h : ir_table K) :
    Range.Fixed K S ∧ ir_table (rg_part K S) ↔ ∀ x, S x := by
  refine ⟨fun v => rg_restrict h v.1 v.2,fun all => ⟨?_,rg_whole h all⟩⟩
  obtain ⟨_,o,_⟩ := rg_view h
  exact ⟨⟨o,all o⟩,fun x => ⟨fun _ => ⟨x,.inl (all x),(rg_radial h).1 x⟩,fun _ => all x⟩⟩

theorem rg_reentry (h : ir_table K) :
    Range.Unique K ↔ ir_table (rg_part K (Range.Generated K)) :=
  (ir_generated h).trans ⟨rg_whole h,rg_restrict h (rg_generated_fixed h)⟩

theorem rg_only (h : ir_table K) :
    (Range.Fixed K (fun _ => True) ∧ ir_table (rg_part K (fun _ => True))) ∧
    ∀ S T, Range.Fixed K S → ir_table (rg_part K S) →
      Range.Fixed K T → ir_table (rg_part K T) → ∀ x, S x ↔ T x :=
  ⟨(rg_exact h).mpr (fun _ => trivial),fun _ _ v l w u x =>
    ⟨fun _ => rg_restrict h w u x,fun _ => rg_restrict h v l x⟩⟩

#print axioms rg_onto
#print axioms rg_part
#print axioms rg_restrict
#print axioms rg_whole
#print axioms rg_exact
#print axioms rg_reentry
#print axioms rg_only
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
