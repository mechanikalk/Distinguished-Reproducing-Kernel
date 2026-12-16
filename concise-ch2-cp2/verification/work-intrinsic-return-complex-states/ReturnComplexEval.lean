import ReturnComplexBase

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

/-- An original scalar is read as the two principal states of its
    coordinates in a frame with a chosen skew-adjoint unit. -/
def cs_eval (Q : X → X → Prop) (e f i x : X) (α : (X → Prop) × (X → Prop)) :=
  ∃ a b, Cartesian Q e f i x a b ∧ sd_eq α.1 (mc_point Q e f a) ∧ sd_eq α.2 (mc_point Q e f b)

theorem cs_eval_state (s : Start Q e f o) (xa : cs_eval Q e f i x α) :
    cs_state Q e f α := by
  obtain ⟨_,_,g,eq₁,eq₂⟩ := xa
  exact ⟨sd_state (mc_principal s g.realPart) (sd_symm eq₁),
    sd_state (mc_principal s g.imagPart) (sd_symm eq₂)⟩

theorem cs_eval_radial (_s : Start Q e f o) (xa : cs_eval Q e f i x α) :
    Radial Q e x := by
  obtain ⟨_,_,g,_⟩ := xa
  exact g.radial

theorem cs_eval_congr (xa : cs_eval Q e f i x α) (eq : cs_eq α β) :
    cs_eval Q e f i x β := by
  obtain ⟨a,b,g,q,r⟩ := xa
  exact ⟨a,b,g,sd_trans (sd_symm eq.1) q,sd_trans (sd_symm eq.2) r⟩

theorem cs_eval_unique (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (xa : cs_eval Q e f i x α) (xb : cs_eval Q e f i x β) : cs_eq α β := by
  obtain ⟨a,b,g,q,r⟩ := xa
  obtain ⟨c,d,j,t,u⟩ := xb
  obtain ⟨rfl,rfl⟩ := cx_unique s.1.spine (cx_ab s) ph g j
  exact ⟨sd_trans q (sd_symm t),sd_trans r (sd_symm u)⟩

theorem cs_eval_pin (s : Start Q e f o) (fx : Adjoint Q e f x x) (fy : Adjoint Q e f y y)
    (ux : sd_eq U (mc_point Q e f x)) (uy : sd_eq U (mc_point Q e f y)) : x=y := by
  have same := sd_trans (sd_symm ux) uy
  have p := s.1.spine
  exact norm_antisymm p ((same x).mp (norm_refl p fx.1)) ((same y).mpr (norm_refl p fy.1))

theorem cs_eval_inj (s : Start Q e f o) (xa : cs_eval Q e f i x α)
    (ya : cs_eval Q e f i y α) : x=y := by
  obtain ⟨a,b,g,q,r⟩ := xa
  obtain ⟨c,d,j,t,u⟩ := ya
  obtain rfl := cs_eval_pin s g.realPart j.realPart q t
  obtain rfl := cs_eval_pin s g.imagPart j.imagPart r u
  exact g.single s.1.spine j

theorem cs_eval_eq (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β) : x=y ↔ cs_eq α β :=
  ⟨fun eq => cs_eval_unique s ph (eq ▸ xa) yb,fun eq => cs_eval_inj s (cs_eval_congr xa eq) yb⟩

theorem cs_eval_total (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (rx : Radial Q e x) : ∃ α, cs_eval Q e f i x α := by
  obtain ⟨a,b,g⟩ := cartesian_exists s.1.spine (cx_ab s) ph rx
  exact ⟨(mc_point Q e f a,mc_point Q e f b),a,b,g,sd_refl,sd_refl⟩

theorem cs_eval_real (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (fx : Adjoint Q e f x x) :
    cs_eval Q e f i x (cs_real Q e f o (mc_point Q e f x)) :=
  ⟨x,o,cx_embed s.1.spine (cx_live s.1.spine ph).1 fx,sd_refl,sd_refl⟩

theorem cs_eval_zero (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    cs_eval Q e f i o (cs_zero Q e f o) :=
  cs_eval_real s ph (adjoint_zero s.1.spine)

theorem cs_eval_one (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    cs_eval Q e f i e (cs_one Q e f o) :=
  cs_eval_real s ph (adjoint_unit s.1.spine)

theorem cs_eval_phase (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    cs_eval Q e f i i (mc_point Q e f o,mc_point Q e f e) :=
  ⟨o,e,cx_axis_i s.1.spine (cx_live s.1.spine ph).1,sd_refl,sd_refl⟩

theorem cs_eval_image (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    (∃ x, cs_eval Q e f i x α) ↔ mc_real Q e f α.1 ∧ mc_real Q e f α.2 := by
  constructor
  · rintro ⟨x,a,b,g,q,r⟩
    exact ⟨⟨a,g.realPart,q⟩,⟨b,g.imagPart,r⟩⟩
  rintro ⟨⟨a,fa,q⟩,⟨b,fb,r⟩⟩
  obtain ⟨x,g,_⟩ := cartesian_point s.1.spine (cx_live s.1.spine ph).1 fa fb
  exact ⟨x,a,b,g,q,r⟩

theorem cs_eval_onto (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    (∀ α, cs_state Q e f α → ∃ x, cs_eval Q e f i x α) ↔
    (∀ U, mc_state Q e f U → mc_real Q e f U) := by
  constructor
  · intro full U u
    exact ((cs_eval_image s ph).mp (full _ (cs_real_state s u))).1
  intro full α a
  exact (cs_eval_image s ph).mpr ⟨full _ a.1,full _ a.2⟩

theorem cs_eval_joint (h : rf_law Q e o) (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    (∀ α, cs_state Q e f α → ∃ x, cs_eval Q e f i x α) ↔
    hr_hit Q e o ∧ sd_fixed Q e f o :=
  (cs_eval_onto s ph).trans (sd_joint h s)

theorem cs_eval_closed (h : rf_solution Q e K L) (m : cx_frame K e R E F O)
    (ph : AxialPhase R E F O I) :
    (∀ α, cs_state R E F α → ∃ x, cs_eval R E F I x α) ↔ rv_closed K :=
  (cs_eval_joint m.1 m.2.1 ph).trans (sd_closed h m).symm

#print axioms cs_eval
#print axioms cs_eval_state
#print axioms cs_eval_radial
#print axioms cs_eval_congr
#print axioms cs_eval_unique
#print axioms cs_eval_pin
#print axioms cs_eval_inj
#print axioms cs_eval_eq
#print axioms cs_eval_total
#print axioms cs_eval_real
#print axioms cs_eval_zero
#print axioms cs_eval_one
#print axioms cs_eval_phase
#print axioms cs_eval_image
#print axioms cs_eval_onto
#print axioms cs_eval_joint
#print axioms cs_eval_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
