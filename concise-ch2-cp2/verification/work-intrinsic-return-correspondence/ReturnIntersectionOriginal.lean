import ReturnIntersectionSolution
import ReturnInducedOriginal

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

/-- Exhaustion by the intersection passes across any incidence bridge at
    the marked point. Both axes are already present in the given planes. -/
theorem ix_transfer (s : Start Q e f o) (t : Start R E F O)
    (d : Bridge Q R T) (w : T e E) (all : ∀ x, idc_core Q e f o x) :
    ∀ y, idc_core R E F O y := by
  obtain ⟨T₁,m⟩ := cx_field_of s t d w
  have p := s.1.spine
  have q := t.1.spine
  have a : gp_axis Q e f R E F T₁ :=
    ⟨⟨fun i => ⟨(m.1.1 i).1,_,i⟩,m.1.2.1,fun _ u => u,m.1.2.2.2⟩,
      fun i => (m.1.1 i).2,m.2,(cx_field_unit p q m).1,fun i j => cx_field_single p q m i j,
      fun i j => cx_field_injective p q m i j⟩
  intro y V v
  obtain ⟨_,_,r⟩ := q.cover y
  obtain ⟨_,i⟩ := m.1.2.2.1 _ r.1
  obtain ⟨_,j⟩ := m.1.2.2.1 _ r.2.1
  obtain ⟨x,g⟩ := p.incidence.make p.moves (gp_left a i) (gp_left a j)
  exact all x _ (idc_preimage s t a v) y ⟨_,_,_,_,g,r,i,j⟩

theorem ix_image (h : rf_law Q e o) (s : Start Q e f o) (y : X) :
    idc_core Q e f o y ↔ ∃ x, gp_grid (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩
      ⟨f,ix_upright s⟩ Q e f (ix_axis Q e f o) x y := by
  constructor
  · intro v
    let z : Subtype (idc_core Q e f o) := ⟨y,v⟩
    obtain ⟨a,b,g⟩ := (ix_spine h s).cover z
    have k := ix_grid h s g
    exact ⟨z,a,b,a.val,b.val,g,k,⟨rfl,k.1⟩,⟨rfl,k.2.1⟩⟩
  rintro ⟨_,a,b,_,_,_,k,⟨rfl,_⟩,⟨rfl,_⟩⟩
  exact (idc_closed Q e f o).2.2.2.2.2.2 a.property b.property k

/-- Pull an internally generated subplane back to the original labels,
    retaining both signs, including in every recovered frame. -/
theorem ix_pull (h : rf_law Q e o) (s : Start Q e f o) (all : ∀ x, idc_core Q e f o x)
    (k : rf_solution R E C D') (v : cx_frame C E P i' j' o')
    (m : gp_axis Q e f P i' j' G)
    (image : ∀ z, idc_core P i' j' o' z ↔ ∃ x, gp_grid Q e f P i' j' G x z) :
    ∃ H, Bridge (Links C) P H ∧ H E i' ∧
      let V := idc_pull P i' j' o' H
      ∃ u : V E, idc_inside R E C D' V u ∧
        ∃ B, Bridge Q (idc_rel (Links C) V) B ∧ B e ⟨E,u⟩ := by
  obtain ⟨H,d,w,c⟩ := gp_present s k v m
  let V := idc_pull P i' j' o' H
  let W := gp_through (gp_grid Q e f P i' j' G) H
  have im (y : Y) : V y ↔ ∃ x, W x y := by
    constructor
    · rintro ⟨z,yz,l⟩
      obtain ⟨x,a⟩ := (image z).mp l
      exact ⟨x,z,a,yz⟩
    rintro ⟨x,z,a,yz⟩
    exact ⟨z,yz,(image z).mpr ⟨x,a⟩⟩
  have u : V E := ⟨_,w,idc_unit _ _ _ _⟩
  have b : Bridge Q (idc_rel (Links C) V) (idc_trace W V) :=
    idc_graph c.1 c.2.2.1 im
  have ee : idc_trace W V e ⟨E,u⟩ := c.2.1
  have j := idc_cut (tn_direct h) c.1 c.2.1 c.2.2.1
    (idc_single s v.2.1 m d w (rf_again k).1.1) c.2.2.2.1 c.2.2.2.2.1 im u
  obtain ⟨a,az⟩ := d.right o'
  have z : W o a := ⟨o',gp_grid_axis s v.2.1 m (gp_zero s v.2.1 m),az⟩
  obtain ⟨l,r⟩ := idc_links s k c b ⟨a,z,(d.origin az).mpr v.2.1.1.spine.origin⟩
  refine ⟨H,d,w,u,⟨idc_either k u j r,l,r,?_,?_⟩,_,b,ee⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,p,q⟩ := c
    intro i j z t
    obtain ⟨x,xi⟩ := b.right i
    obtain ⟨y,yj⟩ := b.right j
    apply (im z).mpr
    rcases t with t|t
    · obtain ⟨l,_,a⟩ := (p xi yj z).mp t
      exact ⟨l,a⟩
    obtain ⟨l,_,a⟩ := (q xi yj z).mp t
    exact ⟨l,a⟩
  intro Z' R' i j o t
  obtain ⟨J,c',u'⟩ := t.2.2
  have d' : Bridge (idc_rel (Links C) V) R' J :=
    ⟨c'.left,c'.right,fun i j => (l _ _).trans (c'.edge i j)⟩
  exact ix_transfer s t.2.1 (idc_across b.flip d') ⟨_,ee,u'⟩ all

theorem ix_actual (k : rf_solution R E C D') (v : cx_frame C E P i' j' o') :
    ∃ H, Bridge (Links C) P H ∧ H E i' ∧
      let V := idc_pull P i' j' o' H
      ∃ u : V E, idc_inside R E C D' V u ∧
        ∃ B, Bridge (idc_rel P (idc_core P i' j' o')) (idc_rel (Links C) V) B ∧
          B ⟨i',idc_unit P i' j' o'⟩ ⟨E,u⟩ :=
  ix_pull (ix_law v.1 v.2.1) (ix_start v.1 v.2.1) (ix_again v.1 v.2.1)
    k v (ix_comparison v.1 v.2.1) (ix_image v.1 v.2.1)

theorem ix_return (h : Concise.ContactInput.datum Q) :
    ∃ (e : X) (K L : X → X → X → Prop) (U : X → Prop) (a : U e), rf_solution Q e K L ∧
      idc_inside Q e K L U a ∧ Concise.ContactInput.datum (idc_rel Q U) ∧
      Concise.ContactInput.datum (idc_rel (Links K) U) ∧
      Concise.ContactInput.datum (idc_rel (Links L) U) ∧
      ∀ sign, Agree (idc_table (Dual Q e sign) U) (Dual (idc_rel Q U) ⟨e,a⟩ sign) := by
  obtain ⟨e,K,k⟩ := sgl_solution.mp h
  obtain ⟨_,_,_,_,_,v⟩ := cx_source k
  obtain ⟨_,_,_,a,i,_⟩ := ix_actual k v
  obtain ⟨q,l,t,x,y⟩ := idc_again a i
  obtain ⟨u,w⟩ := (sgl_equation.mp k).2
  refine ⟨_,_,_,_,a,k,i,q,l,t,?_⟩
  intro sign
  cases sign with
  | true => exact fun _ _ _ => (u _ _ _).symm.trans (x _ _ _)
  | false => exact fun _ _ _ => (w _ _ _).symm.trans (y _ _ _)

#print axioms ix_transfer
#print axioms ix_image
#print axioms ix_pull
#print axioms ix_actual
#print axioms ix_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
