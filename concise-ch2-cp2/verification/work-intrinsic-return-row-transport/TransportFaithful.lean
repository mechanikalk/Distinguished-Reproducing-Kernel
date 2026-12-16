import TransportChain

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

variable {R₀ : X → X → X → X → Prop}

/-- A candidate on the finite charts preserves matched variations in
    one direction. It respects subdivision, reversal and reflection.
    There is no rule here prescribing its value at the blank point. -/
def th_tests (Q : X → X → Prop) (o : X) (R₀ : X → X → X → X → Prop) :=
  (∀ b x u v d k j l, td_transport Q b x u → R₀ b x v d →
    Q x k → IntrinsicSum Q k b j → tf_match Q v j u l → tf_match Q d k x l) ∧
  (∀ b c a x u v d, IntrinsicSum Q b c a → td_transport Q b x u →
    R₀ a x v d → ∃ z, R₀ c u v z ∧ R₀ b x z d) ∧
  (∀ b c x u v d z, IntrinsicSum Q b c o → td_transport Q b x u →
    R₀ b x v d → R₀ c u d z → SameRow Q z v) ∧
  ∀ b c x t v d, IntrinsicSum Q b c o → IntrinsicSum Q x t o →
    R₀ b x v d → R₀ c t v d

/-- The one-way matching implication at the incident pairs determines
    the output at any live input row. -/
theorem th_live (w : rw_marked Q e o f M D P) (nx : ¬ Origin Q x)
    (xu : td_transport Q b x u) (law : th_tests Q o R₀)
    (r : R₀ b x v d) (given : tf_return Q b x v z) : SameRow Q d z := by
  apply tf_separate w nx
  intro k xk
  obtain ⟨j,kb⟩ := (an_group w).reversible.total k b
  obtain ⟨a,vj,_⟩ := ap_total w v j
  obtain ⟨l,ul⟩ := tf_reach w ((xu k j kb).mp xk) vj.1
  have m := (tf_equal w vj ul).mpr am_refl
  have left := law.1 _ _ _ _ _ _ _ _ xu r xk kb m
  have right := (((tc_regular w xu).mp given).2 k j l xk kb).mpr m
  obtain ⟨p,dk,_⟩ := ap_total w d k
  obtain ⟨q,zk,_⟩ := ap_total w z k
  obtain ⟨i,xl,_⟩ := ap_total w x l
  have pq := am_trans ((tf_equal w dk xl).mp left) (am_rev ((tf_equal w zk xl).mp right))
  exact ap_equal w (fun h => h x (w.1 _ _ xk)) (ap_compat w dk am_refl am_refl pq) zk

#print axioms th_tests
#print axioms th_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
