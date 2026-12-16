import TransportRepeat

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

open Concise.ContactInput

/-- The enlarged incidence records the original contact and the two
    matched comparison cells. The original labels embed at v = l = 0. -/
def tg_edge (Q : X → X → Prop) (x v k l : X) := Q x k ∧ matched Q v k x l

theorem tg_symmetric (w : rw_marked Q e o f M D P) (h : tg_edge Q x v k l) :
    tg_edge Q k l x v := by
  obtain ⟨a,vk,_⟩ := ap_total w v k
  obtain ⟨b,xl,_⟩ := ap_total w x l
  have ab := (tf_equal w vk xl).mp (tl_match.mp h.2)
  obtain ⟨r,_,ar,_⟩ := am_star_total w vk.1
  have kv := ap_swap w vk ar
  have lx := ap_swap w xl (am_star_move w ar ab am_refl)
  exact ⟨w.1 _ _ h.1,tl_match.mpr ((tf_equal w lx kv).mpr am_refl)⟩

theorem tg_neutral (w : rw_marked Q e o f M D P) (x k : X) : matched Q o k x o :=
  tl_match.mpr ((tf_equal w (ap_zero w k) (ap_null w (ra_origin w) x)).mpr am_refl)

theorem tg_project (w : rw_marked Q e o f M D P) :
    Q x k ↔ ∃ l, tg_edge Q x v k l := by
  refine ⟨?_,fun ⟨_,p⟩ => p.1⟩
  intro xk
  obtain ⟨a,vk,_⟩ := ap_total w v k
  obtain ⟨l,xl⟩ := tf_reach w xk vk.1
  exact ⟨l,xk,tl_match.mpr ((tf_equal w vk xl).mpr am_refl)⟩

/-- A single comparison-preserving transformation of the enlarged
    relation recovers the base map. At live points it also determines
    the variation. No displacement, derivative or power is specified. -/
theorem tg_iff (w : rw_marked Q e o f M D P) :
    (∀ k j l, shiftBy Q k b j → (tg_edge Q x d k l ↔ tg_edge Q u v j l)) ↔
      translateAll Q b x u ∧ (¬ Origin Q x → variation Q b x v d) := by
  constructor
  · intro h
    have xu : translateAll Q b x u := by
      intro k j kb
      constructor
      · intro xk
        obtain ⟨l,m⟩ := (tg_project (v := d) w).mp xk
        exact ((h k j l kb).mp m).1
      intro uj
      obtain ⟨l,m⟩ := (tg_project (v := v) w).mp uj
      exact ((h k j l kb).mpr m).1
    refine ⟨xu,fun nx => (tl_variation w).mpr (.inl ⟨u,(tl_chart w).mp xu,fun ox => (nx ox).elim,?_⟩)⟩
    intro k j l xk kb
    have s := (tl_add w).mpr kb
    exact ⟨fun a => tl_match.mp ((h k j l s).mp ⟨xk,tl_match.mpr a⟩).2,
      fun a => tl_match.mp ((h k j l s).mpr ⟨(xu _ _ s).mp xk,tl_match.mpr a⟩).2⟩
  rintro ⟨xu,m⟩ k j l kb
  have edge := xu k j kb
  have change (xk : Q x k) : matched Q d k x l ↔ matched Q v j u l := by
    have t := (tl_variation w).mp (m (fun h => h k xk))
    have r := (tc_regular w ((tl_chart w).mp xu)).mp t
    exact tl_match.trans ((r.2 k j l xk ((tl_add w).mp kb)).trans tl_match.symm)
  exact ⟨fun h => ⟨edge.mp h.1,(change h.1).mp h.2⟩,
    fun h => ⟨edge.mpr h.1,(change (edge.mpr h.1)).mpr h.2⟩⟩

theorem tg_exact (h : rows Q) :
    ∃ o, Origin Q o ∧ (∀ x k, tg_edge Q x o k o ↔ Q x k) ∧
      (∀ x v k l, tg_edge Q x v k l → tg_edge Q k l x v) ∧
      (∀ x v k, Q x k ↔ ∃ l, tg_edge Q x v k l) ∧
      ∀ b x d u v, (∀ k j l, shiftBy Q k b j → (tg_edge Q x d k l ↔ tg_edge Q u v j l)) ↔
        translateAll Q b x u ∧ (¬ Origin Q x → variation Q b x v d) := by
  obtain ⟨_,o,_,_,_,_,w⟩ := rw_literal.mp h
  exact ⟨o,ra_origin w,fun _ _ => ⟨fun a => a.1,fun p => ⟨p,tg_neutral w _ _⟩⟩,
    fun _ _ _ _ => tg_symmetric w,fun _ _ _ => tg_project w,fun _ _ _ _ _ => tg_iff w⟩

#print axioms tg_edge
#print axioms tg_symmetric
#print axioms tg_neutral
#print axioms tg_project
#print axioms tg_iff
#print axioms tg_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
