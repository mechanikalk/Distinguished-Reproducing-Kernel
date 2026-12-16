import RelationalTrial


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

local notation "L" => Links K

/-- Equality in both pencils is only required to detect incidence.
    No hypothesis about agreement of the other table entries. -/
def rl_detect (Q : X → X → Prop) (e f : X) :=
  ∀ x y, Same Q e x y → Same Q f x y → SameRow Q x y

theorem rl_roots (rep : rl_round L e o) (ho : Origin L o) : pr_repeat L e := by
  intro a ra na
  obtain ⟨z,h⟩ := (rep a ra).resolve_left (fun eq => na (eq.symm ▸ ho))
  obtain ⟨M,N,m,ez,za⟩ := (h a).mpr rfl
  exact ⟨z,M,N,⟨m.1.1,m.1.2.1⟩,m.2.1,fun u v => (m.2.2 u v).1,ez,za⟩

theorem rl_site (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (det : rl_detect L e f) (w : Trial K e f o) (ne : ¬ Origin L e) :
    WeakSite L e f o ∧ Spine L e f o := by
  obtain ⟨_,_,_,_,_,⟨_,_,_,m,me,_⟩,stop,_⟩ := (g o e e).mp (w.1 e)
  have site := w.site ne (stop_thin (rl_rows g) stop) det m me
    (fun x => rl_address g (part x))
  exact ⟨site,site.spine m me ne⟩

theorem rl_observed (g : Agree K (JointRead K e f o)) (w : Trial K e f o)
    (site : WeakSite L e f o) (p : Spine L e f o) :
    Observed L K e f o := by
  have a : Expansion L K e f o (JointStop K e f o) :=
    expand_at site (fun _ _ => Or.inl) w.populated fun x y z =>
      (g x y z).trans (joint_evolve p w x y z)
  exact expand_at site (fun _ _ => Or.inl) w.populated fun x y z =>
    (g x y z).trans ((joint_direct p w a.contact x y z).trans (direct_observe p K x y z))

/-- Derive recognition and the entire substitution law. The probe
    repetitions force multiplication by a central scalar and a
    square root on every live ray. Centrality gives recognition. -/
theorem rl_close (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (det : rl_detect L e f) (w : Trial K e f o)
    (ne : ¬ Origin L e) : pp_input K e f o := by
  obtain ⟨site,p⟩ := rl_site g part det w ne
  have a := rl_observed g w site p
  obtain ⟨comm,sq⟩ := pr_arithmetic p (rl_roots rep w.2.1)
  have d := a.datum (a.recognized_iff.mpr comm)
  have r := datum_returns_at d
  exact pp_exact.mpr ⟨r,(script_sign_history_iff r).mpr ((script_sign_squares_iff r).mpr sq)⟩

theorem rl_restore (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (det : rl_detect L e f)
    (sweep : RawOrient K e) (swap : RawSwap K e f) (ne : e≠f) :
    OrbitEquation K e f o ∧ lg_repeat K e o ∧ pp_input K e f o := by
  obtain ⟨w,live⟩ := rl_trial g part rep sweep swap ne
  have h := rl_close g part rep det w live
  obtain ⟨r,hist⟩ := pp_exact.mp h
  exact ⟨r.2,(lg_history r).mpr hist,h⟩

#print axioms rl_detect
#print axioms rl_roots
#print axioms rl_site
#print axioms rl_observed
#print axioms rl_close
#print axioms rl_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
