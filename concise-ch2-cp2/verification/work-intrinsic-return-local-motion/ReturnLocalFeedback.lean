import ReturnLocalColumn
import ReturnLocalDatum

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

theorem lm_echo_push (g : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (ee : T e E)
    (k : ir_carry T K C) (h : lm_echo Q e K) : lm_echo R E C := by
  intro a b cell
  obtain ⟨x,xa⟩ := g.right a
  obtain ⟨z,zb⟩ := g.right b
  obtain ⟨y,u,v,yu,yv,q⟩ := h x z ((k xa ee zb).mpr cell)
  obtain ⟨y',dy⟩ := g.left y
  obtain ⟨u',du⟩ := g.left u
  obtain ⟨v',dv⟩ := g.left v
  refine ⟨y',u',v',(k dy ee du).mp yu,(k ee dy dv).mp yv,?_⟩
  intro A B m
  have sr := ir_push_sym g sy
  exact (ir_hit g.flip sr m zb ee).trans
    ((q _ _ (ir_pair g.flip m)).trans (ir_hit g.flip sr m du dv).symm)

/-- A separated chart exists before the condition on motions
    moving the reference direction has been imposed. -/
theorem lm_prechart (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      Bridge Q R G ∧ (∀ u v, SameRow R u v → u=v) ∧ G e E ∧ G o O ∧ Start R E F O := by
  obtain ⟨Y,R,G,d,sep⟩ := lm_rows g s b
  obtain ⟨E,ee⟩ := d.left e
  obtain ⟨O,oo⟩ := d.left o
  have p : DistinctAxis R E := fun _ r => sep _ _ r
  have t : Thin R := fun r n => n (sep _ _ r)
  obtain ⟨F,st⟩ := lm_start t (lm_carry_base d ee oo p g)
    ((lm_support_map d g.1 ee).mp s) ((lm_bound_map d g.1 ee).mp b)
  exact ⟨Y,R,G,E,F,O,d,sep,ee,oo,st⟩

theorem lm_feedback (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e) :
    lm_mobile Q e ↔ lm_echo Q e (Dual Q e true) := by
  obtain ⟨Y,R,G,E,_,_,d,sep,ee,_,st⟩ := lm_prechart g s b
  have p : DistinctAxis R E := fun _ r => sep _ _ r
  have k : ir_carry G (Dual Q e true) (Dual R E true) :=
    ir_carry_dual (lm_axis_distinct g) p d ee true
  apply (lm_mobile_map d g.1 ee).trans
  apply (lm_echo_chart st).trans
  exact ⟨lm_echo_push d.flip (ir_push_sym d g.1) ee (fun a b c => (k a b c).symm),
    lm_echo_push d g.1 ee k⟩

theorem lm_storage (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      Bridge Q R G ∧ (∀ u v, SameRow R u v → u=v) ∧ G e E ∧ G o O ∧ Start R E F O ∧
      (lm_mobile Q e ↔ ∀ S : Y → Prop, Batch S → (∃ x, S x) →
        ∃ T, cl_larger (ev_kernel R E) S T) := by
  obtain ⟨Y,R,G,E,F,O,d,sep,ee,oo,st⟩ := lm_prechart g s b
  refine ⟨Y,R,G,E,F,O,d,sep,ee,oo,st,?_⟩
  exact (lm_mobile_map d g.1 ee).trans ((lm_echo_chart st).trans
    ((lm_echo_eq (ev_formula (ev_start.mpr ⟨_,st⟩))).symm.trans (lm_batch st)))

theorem lm_return_iff :
    lm_test Q e o D ↔ (∀ x y, Q x y → Q y x) ∧ sc_pair Q D D ∧
      lm_anchored (ProbeHit Q D) e o ∧ lm_support (ProbeHit Q D) e ∧
      lm_bound (ProbeHit Q D) e ∧ lm_echo (ProbeHit Q D) e (Dual (ProbeHit Q D) e true) := by
  constructor
  · rintro ⟨a,d,g,s,b,m⟩
    exact ⟨a,d,g,s,b,(lm_feedback (lm_anchor_iff.mp g) s b).mp m⟩
  rintro ⟨a,d,g,s,b,m⟩
  exact ⟨a,d,g,s,b,(lm_feedback (lm_anchor_iff.mp g) s b).mpr m⟩

#print axioms lm_echo_push
#print axioms lm_prechart
#print axioms lm_feedback
#print axioms lm_storage
#print axioms lm_return_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
