import TransportTest
import TransportDual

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

/-- Compare displacements at every incident pair. At a blank row there
    is no incident pair, so retain the initial comparison unit there. -/
def tf_lift (Q : X → X → Prop) (b x u v d : X) :=
  (Origin Q x → SameRow Q d v) ∧
  ∀ k j l, Q x k → IntrinsicSum Q k b j →
    (tf_match Q d k x l ↔ tf_match Q v j u l)

theorem tf_unique (w : rw_marked Q e o f M D P)
    (p : tf_lift Q b x u v d) (r : tf_lift Q b x u v z) : SameRow Q d z := by
  rcases ag_classify w x with ox|⟨i,xi⟩
  · exact am_trans (p.1 ox) (am_rev (r.1 ox))
  apply tf_detect w (fun h => h i xi)
  intro k l xk
  obtain ⟨j,kj⟩ := (an_group w).reversible.total k b
  exact (p.2 k j l xk kj).trans (r.2 k j l xk kj).symm

theorem tf_incident (w : rw_marked Q e o f M D P) (sign : td_sign Q e o y b)
    (xk : Q x k) (kb : IntrinsicSum Q k b j) (vz : rmv Q e o x y v z) :
    ∃ r, ap_value Q e o z k r ∧ ap_value Q e o v j r := by
  obtain ⟨s,se,ss,sy⟩ := td_level w sign
  obtain ⟨a,c,vy,ax,vc⟩ := vz
  obtain ⟨n,xn,_⟩ := ap_total w x k
  have ns := (ac_level w xn.1 (ad_axis w sy) se).mpr ((ap_contact xn).mp xk)
  have xs := ap_compat w xn am_refl am_refl ns
  obtain ⟨i,as',_⟩ := am_total w vy.1 s
  have ck := ap_linear w xs ax as'
  have vb := ah_right w vy ss sy as'
  obtain ⟨m,vk,_⟩ := ap_total w v k
  obtain ⟨r,mi⟩ := (an_group w).reversible.total m i
  exact ⟨r,ap_add w vk ck vc mi,ah_add_right w vk vb kb mi⟩

theorem tf_blank (w : rw_marked Q e o f M D P) (ox : Origin Q x)
    (xy : ap_value Q e o x y a) (ea : IntrinsicSum Q e a q)
    (vz : rmv Q e o x y v z) (qd : am_mul Q e o q z d) : SameRow Q d v := by
  have g := an_group w
  have xo := (am_is_zero w).mp ox
  have ao := ap_unique w xy (ap_compat w (ap_zero w y) (am_rev xo) am_refl am_refl)
  have qe := g.single ((ag_rows w am_refl ao am_refl).mp ea) (g.reversible.zero g.origin e).2
  obtain ⟨_,c,_,m,s⟩ := vz
  have co := (am_zero w m).mpr (.inr xo)
  have zv := g.single s (g.reversible.zero ((am_is_zero w).mpr co) v).2
  exact am_congr w qd am_one_left qe zv

theorem tf_realize (w : rw_marked Q e o f M D P) (sign : td_sign Q e o y b)
    (xu : ta_chart Q e o y x u) (xy : ap_value Q e o x y a) (ea : IntrinsicSum Q e a q)
    (vz : rmv Q e o x y v z) (qd : am_mul Q e o q z d) : tf_lift Q b x u v d := by
  refine ⟨fun ox => tf_blank w ox xy ea vz qd,?_⟩
  intro k j l xk kb
  obtain ⟨r,zk,vj⟩ := tf_incident w sign xk kb vz
  obtain ⟨s,ul,_⟩ := ap_total w u l
  obtain ⟨i,qr,_⟩ := am_total w (ad_axis w qd) r
  obtain ⟨m,qs,_⟩ := am_total w (ad_axis w qd) s
  have dk := ap_linear w zk qd qr
  have xl := ap_linear w ul ((ta_normal w xy ea).mp xu) qs
  exact (tf_equal w dk xl).trans (((am_cancel w (ta_live w xy ea xu) qr qs).symm).trans
    (tf_equal w vj ul).symm)

theorem tf_shift (dd : SameRow Q d z)
    (t : tf_lift Q b x u v z) : tf_lift Q b x u v d := by
  refine ⟨fun ox => am_trans dd (t.1 ox),?_⟩
  intro k j l xk kb
  apply Iff.trans _ (t.2 k j l xk kb)
  exact ⟨fun h H J p i r a c => (dd i).symm.trans (h H J p i r a c),
         fun h H J p i r a c => (dd i).trans (h H J p i r a c)⟩

/-- At finite images the relation is forced by matched comparisons.
    Assign the blank row at a missing image. -/
def tf_return (Q : X → X → Prop) (b x v d : X) :=
  (∃ u, td_transport Q b x u ∧ tf_lift Q b x u v d) ∨
  ((¬ ∃ u, td_transport Q b x u) ∧ Origin Q d)

theorem tf_normal (w : rw_marked Q e o f M D P) (sign : td_sign Q e o y b)
    (xy : ap_value Q e o x y a) (ea : IntrinsicSum Q e a q)
    (vz : rmv Q e o x y v z) :
    tf_return Q b x v d ↔ am_mul Q e o q z d := by
  have rq := an_sum_axis w am_unit xy.1 ea
  obtain ⟨i,qi,_⟩ := am_total w rq z
  constructor
  · rintro (⟨u,xu,t⟩|⟨no,od⟩)
    · have r := tf_realize w sign ((td_iff w sign).mpr xu) xy ea vz qi
      exact am_move w qi am_refl am_refl (tf_unique w r t)
    obtain ⟨k,_,kb⟩ := (an_group w).inverse b
    have pole := (td_pole w sign xy kb).mp ((td_recover w kb).mpr no)
    exact .inl ⟨(an_group w).single ea pole,(am_is_zero w).mp od⟩
  intro qd
  obtain ⟨k,_,kb⟩ := (an_group w).inverse b
  rcases td_cases (x := x) w kb with xk|⟨u,xu⟩
  · have qo := (an_group w).single ea ((td_pole w sign xy kb).mp xk)
    exact .inr ⟨(td_recover w kb).mp xk,(am_is_zero w).mpr ((am_zero w qd).mpr (.inl qo))⟩
  exact .inl ⟨u,xu,tf_realize w sign ((td_iff w sign).mpr xu) xy ea vz qd⟩

#print axioms tf_lift
#print axioms tf_unique
#print axioms tf_incident
#print axioms tf_blank
#print axioms tf_realize
#print axioms tf_shift
#print axioms tf_return
#print axioms tf_normal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
