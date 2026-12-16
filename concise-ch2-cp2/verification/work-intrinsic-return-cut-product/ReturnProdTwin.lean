import ReturnProdAssoc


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

/-- A bound on the products of generated nonnegative members bounds
    every product in the cut. Close one input at a time by division,
    then pass from the raw products to their hull. -/
theorem pm_probes (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    {V : X → Prop} (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) :
    lub_upper Q e f (pm_mul Q e f o U V) d ↔
      lub_upper Q e f (pm_raw Q e f o (fun x => cb_constructible Q e f o x ∧ U x)
        (fun y => cb_constructible Q e f o y ∧ V y)) d := by
  constructor
  · rintro ⟨fd,top⟩
    refine ⟨fd,?_⟩
    rintro z ⟨x,y,⟨_,ux⟩,ox,⟨_,vy⟩,oy,xy⟩
    exact top z (pm_intro s ux ox vy oy xy)
  intro test
  have fu : ∀ x, (cb_constructible Q e f o x ∧ U x) → Adjoint Q e f x x :=
    fun _ ux => mc_fixed u.1 ux.2
  have fv : ∀ y, (cb_constructible Q e f o y ∧ V y) → Adjoint Q e f y y :=
    fun _ vy => mc_fixed v.1 vy.2
  refine ⟨test.1,fun _ prod => prod.2 d ⟨test.1,?_⟩⟩
  rintro z ⟨x,y,ux,ox,vy,oy,xy⟩
  refine (pm_residual h s fu ⟨cb_zero,u.2⟩ oy test.1).mpr ?_
    x z ((mc_probe_hull h s bd u.1).mp ux) ox xy
  intro a c ua oa ay
  refine (pm_residual h s fv ⟨cb_zero,v.2⟩ oa test.1).mpr ?_
    y c ((mc_probe_hull h s bd v.1).mp vy) oy (cx_ab s ay)
  exact fun b l vb ob ba => test.2 l ⟨a,b,ua,oa,vb,ob,cx_ab s ba⟩

/-- A matching upper bound can be tested entirely on generated
    factors. The correspondence preserves their signs and products. -/
theorem pm_twin_forward (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) {A : X → Prop} {B : Y → Prop}
    (u : mc_pos Q e f o U) (v : mc_pos R E F O V)
    (a : mc_pos Q e f o A) (b : mc_pos R E F O B)
    (w : mc_twin T U V) (z : mc_twin T A B) (xi : T x I) (px : pm_mul Q e f o U A x) :
    pm_mul R E F O V B I := by
  apply (mc_upper_probes k t bd' (pm_pos t v b).1 (cb_real t (m.1 xi).2)).mpr
  intro J cj top
  obtain ⟨d,dj⟩ := m.2.2.1 J cj
  apply ge_match_order h s t m xi dj
  have bound : lub_upper Q e f (pm_mul Q e f o U A) d := by
    apply (pm_probes h s bd u a).mpr
    refine ⟨cb_real s (m.1 dj).1,?_⟩
    rintro l ⟨r,q,⟨cr,ur⟩,hr,⟨cq,aq⟩,hq,rq⟩
    obtain ⟨r',rr⟩ := m.2.1 r cr
    obtain ⟨q',qq⟩ := m.2.1 q cq
    obtain ⟨l',ll⟩ := m.2.1 l (cb_mul cr cq rq)
    have zero := (ge_match_unit s t m).2
    have prod := (m.2.2.2.2 rr qq ll).mp rq
    exact (ge_match_order_iff h s t m ll dj).mpr
      (top.2 l' (pm_intro t ((w r r' rr).mp ur) (ge_match_order h s t m zero rr hr)
        ((z q q' qq).mp aq) (ge_match_order h s t m zero qq hq) prod))
  exact bound.2 x px

theorem pm_twin (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) {A : X → Prop} {B : Y → Prop}
    (u : mc_pos Q e f o U) (v : mc_pos R E F O V)
    (a : mc_pos Q e f o A) (b : mc_pos R E F O B)
    (w : mc_twin T U V) (z : mc_twin T A B) :
    mc_twin T (pm_mul Q e f o U A) (pm_mul R E F O V B) :=
  fun _ _ i => ⟨pm_twin_forward h s bd k t bd' m u v a b w z i,
    pm_twin_forward k t bd' h s bd (cx_reverse m) v u b a (mc_flip w) (mc_flip z) i⟩

#print axioms pm_probes
#print axioms pm_twin_forward
#print axioms pm_twin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
