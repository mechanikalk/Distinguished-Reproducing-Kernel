import RowAreaResults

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

def tf_match (Q : X → X → Prop) (x k y l : X) :=
  ∀ H J, pmv_pair Q H J → ∀ i j, H k i → H l j → (Q x i ↔ Q y j)

theorem tf_equal (w : rw_marked Q e o f M D P)
    (p : ap_value Q e o x k a) (r : ap_value Q e o y l b) :
    tf_match Q x k y l ↔ SameRow Q a b := by
  constructor
  · intro h
    apply ap_sep w p.1 r.1
    intro t rt
    rcases ra_axis w (rw_align rt) with z|⟨H,J,m,et⟩
    · have ht := (am_is_zero w).mpr z
      exact ⟨fun l => (ht a (w.1 _ _ l)).elim,fun l => (ht b (w.1 _ _ l)).elim⟩
    obtain ⟨i,ki⟩ := m.1.1 k
    obtain ⟨j,lj⟩ := m.1.1 l
    exact (p.2 (am_of m et ki)).symm.trans
      ((h H J (pmv_of m) i j ki lj).trans (r.2 (am_of m et lj)))
  intro h H J m i j ki lj
  obtain ⟨t,et⟩ := m.1.1 e
  exact (p.2 (am_of (am_exact w m) et ki)).trans
    ((h t).trans (r.2 (am_of (am_exact w m) et lj)).symm)

theorem tf_reach (w : rw_marked Q e o f M D P) (xk : Q x k)
    (ra : Aligned Q e a) : ∃ l, ap_value Q e o x l a := by
  obtain ⟨b,p,_⟩ := ap_total w x k
  have nb : ¬ SameRow Q b o := fun bo => ra_origin w e ((bo e).mp ((ap_contact p).mp xk))
  obtain ⟨t,tb⟩ := ap_divide w p.1 ra nb
  obtain ⟨r,rr,tr,_⟩ := am_star_total w (ad_axis w tb)
  obtain ⟨l,rl,_⟩ := am_total w rr k
  exact ⟨l,ah_right w p (am_star_rev w tr) rl (ah_reverse w p.1 tb)⟩

theorem tf_separate (w : rw_marked Q e o f M D P) (nx : ¬ Origin Q x)
    (h : ∀ k, Q x k → Same Q k u v) : SameRow Q u v := by
  have g := an_group w
  obtain ⟨d,s⟩ := g.reversible.onto u v
  have silent (k : X) (xk : Q x k) : sx_quiet Q k d :=
    rsp_offset w (fun z => z x (w.1 _ _ xk)) (h k xk) s
  have along : Aligned Q x d :=
    rw_align (.inr (fun ⟨k,xk,dk⟩ => silent k xk k (.inl rfl) dk))
  rcases ag_classify w d with od|⟨i,di⟩
  · exact g.single (g.reversible.zero od u).2 s
  have nd : ¬ Origin Q d := fun z => z i di
  obtain ⟨k,xk⟩ := (ag_classify w x).resolve_left nx
  have q := rsl_reverse w nd (silent k xk)
  have same : Same Q d k o :=
    fun t rt => ⟨fun hit => (q t rt hit).elim,fun hit => (g.origin t hit).elim⟩
  exact (g.origin x (((af_change w nx nd along k o).mp same x (.inl rfl)).mp
    (w.1 _ _ xk))).elim

theorem tf_detect (w : rw_marked Q e o f M D P) (nx : ¬ Origin Q x)
    (h : ∀ k l, Q x k → (tf_match Q u k x l ↔ tf_match Q v k x l)) :
    SameRow Q u v := by
  apply tf_separate w nx
  intro k xk
  obtain ⟨a,uk,_⟩ := ap_total w u k
  obtain ⟨l,xl⟩ := tf_reach w xk uk.1
  obtain ⟨b,vk,_⟩ := ap_total w v k
  have ba := (tf_equal w vk xl).mp ((h k l xk).mp ((tf_equal w uk xl).mpr am_refl))
  exact ap_equal w (fun z => z x (w.1 _ _ xk)) uk (ap_compat w vk am_refl am_refl ba)

#print axioms tf_match
#print axioms tf_equal
#print axioms tf_reach
#print axioms tf_separate
#print axioms tf_detect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
