import ReturnUnitSynthesis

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

/-- Detection at either axis, or a radial source. No equality of
    readings is imposed at any individual step. -/
def ws_step (Q : X → X → Prop) (e f : X) (M : X → X → Prop) :=
  ∀ x u, M x u →
    (∃ t, Radial Q e t ∧ Q u t) ∨ Q x e ∧
      (Radial Q e x ∨
        ∃ t a V, Radial Q f t ∧ Q u t ∧ Bridge Q Q V ∧ V x a ∧ Radial Q e a)

/-- One paired probe meets both diagonal entries for one source
    whose destination is the distinguished label. -/
def ws_positive (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  ∃ k H J, M k o ∧ pmv_pair Q H J ∧ Chain H Q e e ∧ Chain H Q k k

theorem ws_forget (step : sgl_step Q e f M) : ws_step Q e f M :=
  fun x u m => (step x u m).imp id (fun h => ⟨h.1,h.2.imp And.left id⟩)

theorem ws_local (sym : ∀ x y, Q x y → Q y x)
    (m : pmx_map Q M) (oe : M o e) (q : sx_quiet Q e f)
    (r : sgl_axis Q e o) (test : ws_step Q e f M) :
    pmx_step Q e o M ∧
    (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
    (∀ x y u v, M x u → M y v → Q x e → Q y e →
      sx_quiet Q f u → sx_quiet Q f v → SameRow Q x y) := by
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x u xu => (test x u xu).elim Or.inr (fun h => .inl h.1)⟩
  have part {x u} (xu : M x u) (xe : Q x e) :=
    ((test _ _ xu).resolve_left (fun ⟨t,rt,ut⟩ =>
      ((pmx_contact sym step q).2 _ _ xu).mp xe t rt ut)).2
  have axis {x u} (xu : M x u) (xe : Q x e) (fu : sx_quiet Q f u) :=
    (part xu xe).resolve_right (fun ⟨t,_,_,rt,ut,_⟩ => fu t rt ut)
  refine ⟨step,?_,?_⟩
  · intro x xe
    obtain ⟨u,xu⟩ := m.1 x
    rcases part xu xe with rx|⟨_,a,V,_,_,v,xa,ra⟩
    · exact ⟨x,Eq,⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
        by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,x,rx,fun _ => Iff.rfl⟩
    exact ⟨a,V,v,xa,a,ra,fun _ => Iff.rfl⟩
  · intro x y u v xu yv xe ye fu fv
    exact sgl_project r xe ye (axis xu xe fu) (axis yv ye fv)

theorem ws_weak (sym : ∀ x y, Q x y → Q y x) (m : pmx_map Q M)
    (oe : M o e) (r : sgl_axis Q e o) (q : sx_quiet Q e f)
    (d : Bridge Q Q D) (fe : D f e) (split : ws_step Q e f M) :
    still_weak Q e o M := by
  obtain ⟨step,loc,proj⟩ := ws_local sym m oe q r split
  have nf : ¬ Origin Q f := fun z => pmx_live sym step ((d.origin fe).mp z)
  refine ⟨sym,step,f,D,q,pmv_turn_of d fe,sgl_distinct sym (ge_off sym nf q) r,?_⟩
  intro x u xu xe
  obtain ⟨a,V,v,xa,ea⟩ := loc x xe
  refine ⟨a,V,pmv_turn_of v xa,ea,?_⟩
  intro fu y w yw ye fw
  have row := proj _ _ _ _ xu yw xe ye fu fw
  obtain ⟨b,yb⟩ := v.left y
  obtain ⟨i,ri,ia⟩ := ea
  have ab := (ir_push_row v xa yb).mp row
  exact ⟨b,pmv_turn_of v yb,i,ri,fun k => (ia k).trans (ab k)⟩


/-- The geometry of the displacement is available before calibration.
    A single shared reading therefore recovers every diagonal test. -/
theorem ws_positive_iff (b : cpx_base Q e o M) : ws_positive Q e o M ↔ rg_recur Q M := by
  obtain ⟨_,step,f,D,q,d,r,turn⟩ := pmx_restore b
  have zero := (ent_facts b).1
  constructor
  · rintro ⟨k,H,J,ko,p,a,h⟩
    have ke := (step.2.2 _ _ ko).resolve_right (fun ⟨t,_,ot⟩ => zero t ot)
    have rk := rcl_pin b step q d r turn ko ke (fun t _ => zero t)
    have same := (ent_value b p a).mpr h
    obtain ⟨G,g,ek⟩ := (sgl_unit b rk ke).mp same
    exact (ent_diagonal b).mpr ⟨G,g,k,ek,ke⟩
  intro recu
  obtain ⟨k,ko⟩ := step.1.2.1 o
  obtain ⟨G,g,a⟩ := (ent_diagonal b).mp recu
  exact ⟨k,G,G,ko,g,a,((sgl_calibrate b).mp recu k ko G G g).mp a⟩

#print axioms ws_step
#print axioms ws_positive
#print axioms ws_forget
#print axioms ws_local
#print axioms ws_weak
#print axioms ws_positive_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
