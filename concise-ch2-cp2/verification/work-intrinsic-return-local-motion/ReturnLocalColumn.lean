import ReturnLocalRows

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
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- For each output in the reference column, the tests made against
    the unit can all be reproduced by one column entry and its reverse.
    The same entry must work for every motion along lines. -/
def lm_echo (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∀ x z, K x e z → ∃ y u v, K y e u ∧ K e y v ∧
    ∀ A B, sc_pair Q A B → (ProbeHit Q A z e ↔ ProbeHit Q A u v)

theorem lm_column (p : Spine Q e f o) (ax : pj_axis Q e o)
    (eq : Equivalent Q (Links K)) (r : ReturnsAt K e i o) :
    lm_echo Q e K ↔ cl_full K := by
  constructor
  · rintro h D dil ⟨_,_,_,_,_,_,l,m,old⟩
    obtain ⟨x,z,xz,pair⟩ := cl_combine r l m
    obtain ⟨y,u,v,yu,yv,t⟩ := h x z xz
    have new := probes_under eq ((lm_tests p ax).mp t)
    exact ⟨y,e,u,v,yu,yv,(new D dil).mp ((pair D dil).mp old)⟩
  intro full x z xz
  obtain ⟨y,u,v,yu,yv,sq⟩ := pp_root r ((cl_iff r).mp full) xz
  have g := r.spine
  have pair := line_pair g (lg_radial r.2 yu) (Cycle.flip r yv yu) sq
  have same := (probe_equal g (g.unit_pair (product_axis sq)) pair).mpr rfl
  exact ⟨y,u,v,yu,yv,(lm_tests p ax).mpr (probes_under eq.reverse same)⟩

theorem lm_echo_eq (eq : Agree K L) : lm_echo Q e K ↔ lm_echo Q e L :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr (eq _ _ _)
    (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr (eq _ _ _) (and_congr (eq _ _ _) Iff.rfl))

theorem lm_echo_chart (st : Start Q e f o) :
    lm_mobile Q e ↔ lm_echo Q e (Dual Q e true) := by
  have ax := pj_axis_of st
  obtain ⟨K,c⟩ := pj_cell.mp (pj_start.mpr ⟨f,st⟩)
  obtain ⟨k,_,w,_,agree,_⟩ := fj_answers c
  obtain ⟨_,r⟩ := fj_witness k w
  exact (lm_mobile_iff st.1.spine (fun _ _ => lm_motion st.1.spine ax)).trans
    ((pj_motion c).2.2.2.trans
      ((lm_column st.1.spine ax (kp_seen k) r).symm.trans (lm_echo_eq agree)))

/-- Finite extension here includes a fresh bound and storage of all
    pairs of emitted values. No iteration is assumed. -/
theorem lm_batch (st : Start Q e f o) :
    lm_echo Q e (ev_kernel Q e) ↔
      ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger (ev_kernel Q e) S T := by
  have h := ev_start.mpr ⟨_,st⟩
  have one := (lm_mobile_iff st.1.spine (fun _ _ => lm_motion st.1.spine (pj_axis_of st)))
  have grow : pj_one Q ↔ rf_law Q e o := by
    apply Iff.trans _ (rf_old.trans pj_return.symm).symm
    have u := pj_start.mpr ⟨_,st⟩
    exact ⟨fun a => ⟨u.1,u.2,a⟩,fun a => a.2.2⟩
  exact (lm_echo_eq (ev_formula h)).trans
    ((lm_echo_chart st).symm.trans (one.trans (grow.trans (rf_grow h))))

#print axioms lm_echo
#print axioms lm_column
#print axioms lm_echo_eq
#print axioms lm_echo_chart
#print axioms lm_batch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
