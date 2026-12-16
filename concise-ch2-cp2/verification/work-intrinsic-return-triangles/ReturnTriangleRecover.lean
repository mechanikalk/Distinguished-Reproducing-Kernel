import ReturnTriangleDataGram
import ReturnTriangleJoint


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

open Concise.ClaudeModel Concise.ClaudeModel.Fld
variable {B₀ : Type} [Fld B₀]
open Concise.FieldModel (model_grid model_plus model_times model_adjoint)

/-- A single compact radius determines the norm in the two-coordinate
    pairing. This step reads the signed form from the incidence graph. -/
theorem tg_recover_radius {x u : Pt B₀}
    (l : tg_side Concise.ClaudeModel.Q pe true po x po u) :
    Concise.ClaudeModel.h x x = Concise.ClaudeModel.h u u := by
  have form := (tg_radius model_start l true _).mp (tg_model_form true x x)
  have eq := (tg_model_form_iff true u u _).mp form
  exact Fld.add_cancel (show 𝟙 + Concise.ClaudeModel.h x x =
    𝟙 + Concise.ClaudeModel.h u u from congrArg Prod.fst eq)

/-- Either sign of the third side supplies the non-null conditions for
    its four endpoints. No nonzero mixed term is required. -/
theorem tg_recover_live {s : Bool} {x y u v : Pt B₀}
    (k : tg_side Concise.ClaudeModel.Q pe s x y u v) :
    (tg_form s x x ≠ 𝟘 ∧ tg_form s y y ≠ 𝟘) ∧
    (tg_form s u u ≠ 𝟘 ∧ tg_form s v v ≠ 𝟘) := by
  obtain ⟨w,⟨a,h⟩,⟨b,j⟩⟩ := k
  have p := (tg_model_metric_iff s x y a w).mp h
  have q := (tg_model_metric_iff s u v b w).mp j
  exact ⟨⟨p.1,p.2.1⟩,q.1,q.2.1⟩

theorem tg_recover_form (s : Bool) {x y u v : Pt B₀}
    (e : Concise.ClaudeModel.h x y = Concise.ClaudeModel.h u v) :
    tg_form s x y = tg_form s u v := by
  cases s <;> dsimp only [tg_form] <;> rw [e]

/-- Four readings recover the two normalized Gram determinants and
    both cyclic products. The same choice of conjugation works for the
    two signs, because both arise from the same ordered pairing. -/
theorem tg_recover (x y u v : Pt B₀)
    (l : tg_side Concise.ClaudeModel.Q pe true po x po u)
    (r : tg_side Concise.ClaudeModel.Q pe true po y po v)
    (pos : tg_side Concise.ClaudeModel.Q pe true x y u v)
    (neg : tg_side Concise.ClaudeModel.Q pe false x y u v) :
    (∀ s, tg_det s po x y = tg_det s po u v) ∧
    ((∀ s, tg_omega s po x y = tg_omega s po u v) ∨
      (∀ s, tg_omega s po x y = (tg_omega s po u v)†)) := by
  have xx := tg_recover_radius l
  have yy := tg_recover_radius r
  have side (s : Bool) : tg_side Concise.ClaudeModel.Q pe s x y u v := by
    cases s
    · exact neg
    exact pos
  have diag (s : Bool) : tg_diag s po x y = tg_diag s po u v := by
    unfold tg_diag
    rw [tg_data_diag s x u xx,tg_data_diag s y v yy]
  have orient : Concise.ClaudeModel.h x y = Concise.ClaudeModel.h u v ∨
      Concise.ClaudeModel.h x y = Concise.ClaudeModel.h v u := by
    rcases tg_joint model_start l r pos neg (tg_model_pair x y) (tg_model_pair y x)
        (tg_model_pair u v) (tg_model_pair v u) with a|a
    · exact Or.inl (congrArg Prod.fst a.1)
    exact Or.inr (congrArg Prod.fst a.1)
  constructor
  · intro s
    obtain ⟨⟨a,b⟩,_⟩ := tg_recover_live (side s)
    apply (tg_data_overlap_iff s x y u v a b xx yy).mpr
    rcases orient with e|e
    · rw [e]
    rw [e]
    fring [Concise.ClaudeModel.h]
  rcases orient with e|e
  · left
    intro s
    unfold tg_omega
    rw [diag s,tg_left s x,tg_right s y,tg_left s u,tg_right s v,tg_recover_form s e]
  right
  intro s
  obtain ⟨_,a,b⟩ := tg_recover_live (side s)
  rw [tg_gram_omega_star s po u v (tg_data_no s) a b]
  unfold tg_omega
  rw [diag s,tg_left s x,tg_right s y,tg_right s u,tg_left s v,tg_recover_form s e]

#print axioms tg_recover_radius
#print axioms tg_recover_live
#print axioms tg_recover_form
#print axioms tg_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
