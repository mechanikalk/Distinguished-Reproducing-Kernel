import ReturnReadingRecovery
import ReturnReadingView
import ReturnReadingCentre

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Incidence, displacement and two directions of observation.
Every positive reading is visible in the sense that no occupied
row is silent on both directions. -/
def rdr_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
  (∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a) ∧
  ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧
    (∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x) ∧ rg_keep Q e o D

/-- Before testing recurrence the frame already supplies the origin,
all the turns and the intermediate additive geometry. -/
theorem rdr_geometry (h : rdr_base Q e o M) :
    Origin Q o ∧ co_turns Q e o ∧ cf_seed Q e o M := by
  obtain ⟨sym,step,loc,f,D,q,d,fe,seen,r⟩ := h
  obtain ⟨axis,angles⟩ := rg_keep_axis r
  have zero := rg_empty sym step loc q d fe axis seen
  have turn := rg_turns sym step loc zero axis d fe seen
  have st : co_stage Q e o := ⟨sym,zero,⟨M,step⟩,turn,axis⟩
  have nf : ¬ Origin Q f := fun z => ex_live_e sym step ((d.origin fe).mp z)
  obtain ⟨_,pin⟩ := rg_pin st q nf seen
  have turns : co_turns Q e o := ⟨turn,f,D,q,d,fe,rg_trials st q d fe pin angles⟩
  exact ⟨zero,turns,cf_seed_of sym step zero turns⟩

theorem rdr_restore (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (zero : Origin Q o) (turns : co_turns Q e o) : rdr_base Q e o M := by
  have g := cf_seed_of sym step zero turns
  obtain ⟨turn,f,D,q,d,fe,t⟩ := turns
  have nf : ¬ Origin Q f := fun z => ex_live_e sym step ((d.origin fe).mp z)
  have st : co_stage Q e o := ⟨sym,zero,⟨M,step⟩,turn,co_axis t⟩
  exact ⟨sym,step,fun x _ => turn x,f,D,q,d,fe,
    rg_seen_again g st t nf q,rg_saved g st t q d fe⟩

/-- A conditional return at a frozen point is exactly the previous
calibration. This comparison does not require a product recurrence. -/
theorem rdr_calibration (h : rdr_base Q e o M) :
    rg_recur Q M ↔ ∃ G a, sc_pair Q G G ∧ G e a ∧ Q e a := by
  obtain ⟨_,t,g⟩ := rdr_geometry h
  exact ⟨rg_orbit g t,rg_from_orbit g⟩

theorem rdr_marked :
    rdr_base Q e o M ∧ rg_recur Q M ↔ oc_frame Q e o M := by
  constructor
  · rintro ⟨h,r⟩
    obtain ⟨G,u,p,gu,eu⟩ := (rdr_calibration h).mp r
    obtain ⟨z,t,_⟩ := rdr_geometry h
    obtain ⟨turn,f,D,q,d,fe,trial⟩ := t
    have st : co_stage Q e o := ⟨h.1,z,⟨M,h.2.1⟩,turn,co_axis trial⟩
    exact ⟨h.1,h.2.1,h.2.2.1,G,u,f,D,p,gu,eu,q,d,fe,oc_of_trials st d trial q fe eu⟩
  intro h
  obtain ⟨_,zero,t,g⟩ := oc_source h
  obtain ⟨G,u,_,_,p,gu,eu,_⟩ := h.2.2.2
  exact ⟨rdr_restore h.1 h.2.1 zero t,rg_from_orbit g ⟨G,u,p,gu,eu⟩⟩

#print axioms rdr_base
#print axioms rdr_geometry
#print axioms rdr_restore
#print axioms rdr_calibration
#print axioms rdr_marked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
