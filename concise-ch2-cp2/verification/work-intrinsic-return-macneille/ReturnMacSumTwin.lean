import ReturnMacTwin
import ReturnMacAdd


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

/-- Closing the generated members recovers the entire cut. -/
theorem mc_probe_hull (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_state Q e f U) :
    U x ↔ mc_hull Q e f (fun a => cb_constructible Q e f o a ∧ U a) x := by
  apply (u.2.2 x).trans
  exact ⟨fun hx => ⟨hx.1,fun b ub => hx.2 b ((mc_lower_probes h s bd u).mp ub)⟩,
    fun hx => ⟨hx.1,fun b ub => hx.2 b ((mc_lower_probes h s bd u).mpr ub)⟩⟩

/-- Testing sums of generated members suffices to bound the sum of
    the two cuts. First close the two summands, then close their sums. -/
theorem mc_sum_probes (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    {A : X → Prop} (u : mc_state Q e f U) (a : mc_state Q e f A) :
    lub_upper Q e f (mc_sum Q e f U A) d ↔
      lub_upper Q e f (fun z => ∃ x y, (cb_constructible Q e f o x ∧ U x) ∧
        (cb_constructible Q e f o y ∧ A y) ∧ Plus Q e f x y z) d := by
  constructor
  · rintro ⟨fd,top⟩
    refine ⟨fd,?_⟩
    rintro z ⟨x,y,⟨_,ux⟩,⟨_,ay⟩,xy⟩
    exact top z (mc_sum_intro s u a ux ay xy)
  intro test
  have fu : ∀ x, (cb_constructible Q e f o x ∧ U x) → Adjoint Q e f x x :=
    fun _ ux => mc_fixed u ux.2
  have fa : ∀ y, (cb_constructible Q e f o y ∧ A y) → Adjoint Q e f y y :=
    fun _ ay => mc_fixed a ay.2
  have top := (mc_sum_raw_upper s fu fa).mpr test
  refine ⟨test.1,fun _ sum => sum.2 d ⟨test.1,?_⟩⟩
  rintro z ⟨x,y,ux,ay,xy⟩
  exact top.2 z ⟨x,y,(mc_probe_hull h s bd u).mp ux,(mc_probe_hull h s bd a).mp ay,xy⟩

/-- Transfer membership at a generated point by testing every generated
    upper bound in the second plane against matching sums in the first. -/
theorem mc_sum_forward (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) {A : X → Prop} {B : Y → Prop}
    (u : mc_state Q e f U) (v : mc_state R E F V)
    (a : mc_state Q e f A) (b : mc_state R E F B)
    (w : mc_twin T U V) (z : mc_twin T A B) (xi : T x I) (sx : mc_sum Q e f U A x) :
    mc_sum R E F V B I := by
  apply (mc_upper_probes k t bd' (mc_sum_state t v b) (cb_real t (m.1 xi).2)).mpr
  intro J cj top
  obtain ⟨d,dj⟩ := m.2.2.1 J cj
  apply ge_match_order h s t m xi dj
  have bound : lub_upper Q e f (mc_sum Q e f U A) d := by
    apply (mc_sum_probes h s bd u a).mpr
    refine ⟨cb_real s (m.1 dj).1,?_⟩
    rintro l ⟨r,q,⟨cr,ur⟩,⟨cq,aq⟩,rq⟩
    obtain ⟨r',rr⟩ := m.2.1 r cr
    obtain ⟨q',qq⟩ := m.2.1 q cq
    obtain ⟨l',ll⟩ := m.2.1 l (cb_add cr cq rq)
    have add := (m.2.2.2.1 rr qq ll).mp rq
    exact (ge_match_order_iff h s t m ll dj).mpr
      (top.2 l' (mc_sum_intro t v b ((w r r' rr).mp ur) ((z q q' qq).mp aq) add))
  exact bound.2 x sx

theorem mc_sum_twin (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) {A : X → Prop} {B : Y → Prop}
    (u : mc_state Q e f U) (v : mc_state R E F V)
    (a : mc_state Q e f A) (b : mc_state R E F B)
    (w : mc_twin T U V) (z : mc_twin T A B) :
    mc_twin T (mc_sum Q e f U A) (mc_sum R E F V B) :=
  fun _ _ i => ⟨mc_sum_forward h s bd k t bd' m u v a b w z i,
    mc_sum_forward k t bd' h s bd (cx_reverse m) v u b a (mc_flip w) (mc_flip z) i⟩

#print axioms mc_probe_hull
#print axioms mc_sum_probes
#print axioms mc_sum_forward
#print axioms mc_sum_twin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
