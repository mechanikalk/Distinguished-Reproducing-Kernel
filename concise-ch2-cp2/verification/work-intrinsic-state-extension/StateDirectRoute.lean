import StateDirectHistory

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


variable {S T : X → Prop}


/-- A finite round keeps all ordinary outputs and takes only
    points allowed by the direct copying rule. -/
def se_round (K : X → X → X → Prop) (S T : X → Prop) :=
  Batch T ∧ (∀ x, Growth.Step K S x → T x) ∧ ∀ x, T x → st_step K S x

/-- Finite target selection. Distinct targets may use the same
    intermediate point, so no equality decision on X is needed. -/
theorem se_collect (P : X → Prop) (R : X → X → Prop)
    (get : ∀ x, ∃ w, P w ∧ R w x) (ft : Batch T) :
    ∃ W : X → Prop, Batch W ∧ (∀ w, W w → P w) ∧ ∀ x, T x → ∃ w, W w ∧ R w x := by
  obtain ⟨U,fu,eq⟩ := ft
  have h := fu (fun V => ∃ W : X → Prop, Batch W ∧ (∀ w, W w → P w) ∧
      ∀ x, V x → ∃ w, W w ∧ R w x)
    ⟨fun _ => False,⟨fun _ => False,fun _ z _ => z,fun _ => Iff.rfl⟩,
      fun _ bad => bad.elim,fun _ bad => bad.elim⟩ (by
      rintro V x ⟨W,fw,pw,read⟩
      obtain ⟨w,p,r⟩ := get x
      refine ⟨_,Release.insert w fw,?_,?_⟩
      · rintro z (wz|rfl)
        · exact pw z wz
        exact p
      rintro z (vz|rfl)
      · obtain ⟨a,wa,ra⟩ := read z vz
        exact ⟨a,.inl wa,ra⟩
      exact ⟨w,.inr rfl,r⟩)
  obtain ⟨W,fw,pw,read⟩ := h
  exact ⟨W,fw,pw,fun x tx => read x ((eq x).mp tx)⟩

/-- A whole finite target fits in three finite rounds, using a
    single pair of live anchors for all its points. -/
theorem se_route (r : ReturnsAt K e f o) (fs : Batch S) (live : ∃ x, S x) (ft : Batch T) :
    ∃ A B C, se_round K S A ∧ se_round K A B ∧ se_round K B C ∧ (∀ t, T t → C t) ∧
    ∃ y v, se_anchor K S y ∧ A y ∧ B v ∧ ¬ Origin (Links K) v ∧
      (∀ t, A t → ¬ SameRow (Links K) v t) ∧ SameProbes (Links K) y y v y ∧
      ∀ t, T t → ∃ w, B w ∧ SameProbes (Links K) y y w y ∧ SameProbes (Links K) w v t v := by
  obtain ⟨y,h⟩ := se_fresh r fs live
  obtain ⟨m,sm,mm⟩ := h.1
  let A := Growth.Step K S
  have fa := Release.finite_next r fs
  have ay : A y := .inr ⟨m,m,sm,sm,mm⟩
  obtain ⟨v,same,fresh⟩ := st_at r h.2.1 y y fa
  obtain ⟨nv,get⟩ := st_every r h.2.1 same (fresh y ay)
  obtain ⟨W,fw,pw,read⟩ := se_collect (fun w => SameProbes (Links K) y y w y)
    (fun w t => SameProbes (Links K) w v t v) get ft
  let B := fun x => Growth.Step K A x ∨ W x ∨ x=v
  have fb : Batch B := cl_union (Release.finite_next r fa) (Release.insert v fw)
  have bv : B v := .inr (.inr rfl)
  have first : se_round K S A := ⟨fa,fun _ a => a,fun _ a => .inl a⟩
  have second : se_round K A B := by
    refine ⟨fb,fun _ a => .inl a,?_⟩
    rintro x (a|w|rfl)
    · exact .inl a
    · exact st_new r ay ay h.2.1 (pw x w)
    exact st_new r ay ay h.2.1 same
  refine ⟨A,B,_,first,second,⟨cl_union (Release.finite_next r fb) ft,fun _ a => .inl a,?_⟩,
    fun _ t => .inr t,y,v,h,ay,bv,nv,fresh,same,?_⟩
  · rintro x (a|t)
    · exact .inl a
    obtain ⟨w,ww,hit⟩ := read x t
    exact st_new r (show B w from .inr (.inl ww)) bv nv hit
  intro t ht
  obtain ⟨w,ww,hit⟩ := read t ht
  exact ⟨w,.inr (.inl ww),pw w ww,hit⟩

#print axioms se_round
#print axioms se_collect
#print axioms se_route
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
