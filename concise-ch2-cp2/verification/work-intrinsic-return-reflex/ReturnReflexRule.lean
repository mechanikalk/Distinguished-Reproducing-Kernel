import ReturnReflexOffset
import ReturnReflexCanonical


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

/-- No addition, scalar operation, marked frame or displacement rule.
    For each fixed probe and state, changing the first point respects
    all equal projections. A contact returns its own point to the
    empty row. Interchanging both pairs preserves incidence. -/
def rf_rule (Q : X → X → Prop) (A : X → X → X → X → Prop) :=
  (∀ y w, rf_axis Q (fun x u => A x y w u) w) ∧
  (∀ x y, Q x y → ∃ u, A x y x u ∧ Origin Q u) ∧
  ∀ {x y w k u v}, A x y w u → A y x k v → Q w v → Q u k

theorem rf_example (p : Spine Q e f o) (anc : Anchor Q e) :
    rf_rule Q (Deflect Q e) :=
  ⟨fun y w => ⟨fun x => rf_total p x y w,fun z h => rf_neutral p z h,
    fun nk m h j => rf_parallel p nk m h j⟩,
    fun x y c => by
      obtain ⟨u,h⟩ := rf_total p x y x
      exact ⟨u,h,rf_collapse p anc c h⟩,
    fun h t => (rf_adjoint p h t).mpr⟩

theorem rf_take (r : rf_rule Q A) (x y w : X) : ∃ u, A x y w u := (r.1 y w).1 x

theorem rf_raw (sym : ∀ x y, Q x y → Q y x) (r : rf_rule Q A)
    (h : A x y w u) (t : A y x k v) : Q u k ↔ Q w v :=
  ⟨fun l => sym _ _ (r.2.2 t h (sym _ _ l)),r.2.2 h t⟩

theorem rf_at_contact (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A)
    (hit : Q w y) (h : A x y w u) : Deflect Q e x y w u := by
  obtain ⟨a,_,axis⟩ := rf_affine p (r.1 y w)
  obtain ⟨i,ii,zi⟩ := r.2.1 w y hit
  obtain ⟨_,si,ai⟩ := axis ii
  obtain ⟨j,jj⟩ := rf_total p w y w
  have zj := rf_collapse p anc hit jj
  obtain ⟨_,_,wy,sj,aj⟩ := (deflect_iff p).mp jj
  have same : SameRow Q i j := fun t =>
    ⟨fun c => (zi t c).elim,fun c => (zj t c).elim⟩
  have eq := (sum_laws p).cancel ai aj same
  obtain ⟨ra,D,b,d,de,db,bi⟩ := si
  have sc : ProjectiveScale Q e a w _ :=
    ⟨ra,D,b,d,de,db,fun t => (bi t).trans (eq t)⟩
  have val := fixed_scale p (fun z => z _ hit) sc sj
  obtain ⟨v,sv,av⟩ := axis h
  exact (deflect_iff p).mpr ⟨a,v,val.symm ▸ wy,sv,av⟩

#print axioms rf_rule
#print axioms rf_example
#print axioms rf_take
#print axioms rf_raw
#print axioms rf_at_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
