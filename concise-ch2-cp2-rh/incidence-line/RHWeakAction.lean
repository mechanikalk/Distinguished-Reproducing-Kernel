import RHWeakCover
import RHGapCount
import RHScaledPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {A B C E G H I J N U V W Y Z : X}

variable {B₁ B₂ B₃ : X → X → X → Prop}
variable {ξ η μ ν α β γ δ : X}
variable {T T' : X → X → (X → X → X → Prop) → Prop}

/-- Express the boundary readings in the denominator coordinates of
    the old proof. Only at this stage does its recurrence enter. -/
theorem weak_edge_scale (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (pn : NormAt Q e o p n)
    (ax : Aligned Q e x) (ay : Aligned Q e y) (rh : Aligned Q e h) (rj : Aligned Q e j)
    (read : BoundaryRead Q e o (WeakEdge Q e o K L d p x y) h j)
    (pq : am_mul Q e o p q b) (qx : am_mul Q e o q x U) (qh : am_mul Q e o q h H)
    (by' : am_mul Q e o b y Y) (bj : am_mul Q e o b j J) :
    NormStep Q e o z n U H Y J := by
  obtain ⟨r,pr,mult⟩ := pn
  obtain ⟨u,rx,_⟩ := am_total w (am_star_axis w (am_star_rev w pr)) x
  obtain ⟨a,zx,_⟩ := am_total w (am_closed w dd (ad_axis w dd)) x
  obtain ⟨c,pj,_⟩ := am_total w (ad_axis w pq) j
  obtain ⟨uj,ha⟩ := weak_edge_forces w k' l' dd pr rx zx pj ax ay rh rj read
  have rq := ad_axis w qx
  obtain ⟨k,pu,_⟩ := am_total w (ad_axis w pq) u
  obtain ⟨s,qa,_⟩ := am_total w rq a
  obtain ⟨l,qk,_⟩ := am_total w rq k
  obtain ⟨t,qc,_⟩ := am_total w rq c
  have qp := aq_comm w pq rq
  have qJ := am_move w qc am_refl am_refl (am_rev (am_assoc w qp pj bj qc))
  exact ⟨s,l,packet_commute w qx zx qa,ag_distrib w ha qh qa qJ,
    packet_commute w qx (am_compose w mult rx pu) qk,
    ag_distrib w uj (am_compose w qp pu qk) bj by'⟩

theorem weak_combine (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b)
    (one : NormStep Q e o z n u h x j) (two : NormStep Q e o z n v g y k)
    (actual : NormStep Q e o z n U H Y J)
    (cu : Combination Q e o a b u v U) (ch : Combination Q e o a b h g H) :
    Combination Q e o a b x y Y ∧ Combination Q e o a b j k J := by
  obtain ⟨r,cx⟩ := combine_total w ra rb x y
  obtain ⟨s,cj⟩ := combine_total w ra rb j k
  obtain ⟨_,_,zu,hs,nu,nr⟩ := combine_step w one two cu ch cx cj
  obtain ⟨_,_,zu',hj,nu',ny⟩ := actual
  have grp := an_group w
  have sj := grp.single ((ag_rows w am_refl (am_congr w zu zu' am_refl am_refl) am_refl).mp hs) hj
  have ry := grp.single ((ag_rows w (am_congr w nu nu' am_refl am_refl) sj am_refl).mp nr) ny
  obtain ⟨_,_,ax,by',add⟩ := cx
  obtain ⟨_,_,aj,bk,add'⟩ := cj
  exact ⟨⟨_,_,ax,by',(ag_rows w am_refl am_refl ry).mp add⟩,
    ⟨_,_,aj,bk,(ag_rows w am_refl am_refl sj).mp add'⟩⟩

/-- A statement about all stationary trials of a fixed string. -/
def RepresentsForm (Q : X → X → Prop) (e o q u h v g : X)
    (T : X → X → (X → X → X → Prop) → Prop) :=
  ∀ a b c y j Y J F, Aligned Q e a → Aligned Q e b → IntrinsicSum Q a b c →
    Aligned Q e y → Aligned Q e j → T a y F → BoundaryRead Q e o F c j →
    am_mul Q e o q y Y → am_mul Q e o q j J →
      Combination Q e o a b u v Y ∧ Combination Q e o a b h g J

theorem represents_start (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (pn : NormAt Q e o p n) (pe : am_mul Q e o p e q)
    (one : NormStep Q e o z n e e u h) (two : NormStep Q e o z n o e v g) :
    RepresentsForm Q e o q u h v g (fun x y B => B = WeakEdge Q e o K L d p x y) := by
  rintro a b c y j Y J F ra rb ab ry rj rfl read qy qj
  have actual := weak_edge_scale w k' l' dd pn ra ry (an_sum_axis w ra rb ab) rj read
    pe am_one_left am_one_left qy qj
  obtain ⟨left,right⟩ := combine_start w ra rb ab
  exact weak_combine w ra rb one two actual left right

theorem represents_append (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (path : WeakString Q e o K L i d q T)
    (prev : RepresentsForm Q e o q u h v g T)
    (pn : NormAt Q e o p n) (pq : am_mul Q e o p q m)
    (one : NormStep Q e o z n u h x j) (two : NormStep Q e o z n v g y k) :
    RepresentsForm Q e o m x j y k (AppendEdge Q e o K L d p T) := by
  rintro a b c r s Y J B ra rb ab rr rs ⟨l,F,rl,fst,rfl⟩ read my mj
  have left := string_regular w k' l' dd path ra rl fst
  have right := edge_regular w k' l' dd (ad_axis w pq) rl rr
  obtain ⟨t,rt,old,new'⟩ := boundary_split w left right (an_sum_axis w ra rb ab) rs read
  have rq := gaussian_axis w (string_mark w hi path).1
  obtain ⟨U,ql,_⟩ := am_total w rq l
  obtain ⟨H,qt,_⟩ := am_total w rq t
  obtain ⟨cu,ch⟩ := prev a b c l t U H F ra rb ab rl rt fst old ql qt
  have actual := weak_edge_scale w k' l' dd pn rl rr rt rs new' pq ql qt my mj
  exact weak_combine w ra rb one two actual cu ch

#print axioms weak_edge_scale
#print axioms weak_combine
#print axioms RepresentsForm
#print axioms represents_start
#print axioms represents_append
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
