import RHCasimir

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d x y z t s q u v k m n j : X}
variable {K L : X → X → X → Prop}
variable {r h g p l : X}

/-- Flux form of the native projector recurrence. At degree d, n=d+1,
    r=n·v_d, h=(d+2)(r_d−r_{d−1}) and z=μ+1. The next position and flux
    are y and k. All increments use the same recovered unit. -/
def Edge (Q : X → X → Prop) (e o z n r h m y k : X) : Prop :=
  IntrinsicSum Q n e m ∧ ∃ a v t g, IntrinsicSum Q m e a ∧
    am_mul Q e o n v r ∧ am_mul Q e o z v t ∧ IntrinsicSum Q h t k ∧
    am_mul Q e o a g k ∧ IntrinsicSum Q r g y

/-- Finite iteration starting at rank one, position one, flux two.
    The index lives in the recovered scalars, not an ambient sequence. -/
def Prefix (Q : X → X → Prop) (e o z n r h : X) : Prop :=
  ∀ S : X → X → X → Prop,
    (∀ b, IntrinsicSum Q e e b → S e e b) →
    (∀ n r h m y k, S n r h → Edge Q e o z n r h m y k → S m y k) → S n r h

theorem initial (ee : IntrinsicSum Q e e b) : Prefix Q e o z e e b :=
  fun _ init _ => init b ee

theorem advance (path : Prefix Q e o z n r h) (step : Edge Q e o z n r h m y k) :
    Prefix Q e o z m y k :=
  fun S init next => next n r h m y k (path S init next) step

theorem prefix_rank (w : rw_marked Q e o f M D P) (path : Prefix Q e o z n r h) :
    rc_count Q e o n ∧ ro_positive Q e o n := by
  refine path (fun i _ _ => rc_count Q e o i ∧ ro_positive Q e o i) ?_ ?_
  · intro _ _
    exact ⟨rc_succ (rc_null am_refl) ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1,
      ro_unit w⟩
  exact fun _ _ _ _ _ _ ih step => ⟨rc_succ ih.1 step.1,ro_rise w ih.2.1 (ro_unit w) step.1⟩

/-- Solve a rank-weighted equation, including when the right-hand side
    vanishes. Only the coefficient must be positive. -/
theorem solve_scale (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (x : X) : ∃ v, am_mul Q e o n v x := by
  have rn := am_star_axis w (ro_self w pn.1)
  obtain ⟨i,ri,_,_,ni,_,_,_⟩ := am_inverse w rn pn.2
  obtain ⟨v,iv,_⟩ := am_total w ri x
  obtain ⟨y,ny,_⟩ := am_total w rn v
  exact ⟨v,am_move w ny am_refl am_refl
    (am_congr w (am_compose w ni iv ny) am_one_left am_refl am_refl)⟩

theorem edge_total (w : rw_marked Q e o f M D P) (rz : Aligned Q e z)
    (pn : ro_positive Q e o n) (nm : IntrinsicSum Q n e m) (r h : X) :
    ∃ y k, Edge Q e o z n r h m y k := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,ma⟩ := plus m e
  have pa := ro_rise w (ro_rise w pn.1 (ro_unit w) nm).1 (ro_unit w) ma
  obtain ⟨v,nv⟩ := solve_scale w pn r
  obtain ⟨t,zv,_⟩ := am_total w rz v
  obtain ⟨k,ht⟩ := plus h t
  obtain ⟨g,ag⟩ := solve_scale w pa k
  obtain ⟨y,rg⟩ := plus r g
  exact ⟨y,k,nm,a,v,t,g,ma,nv,zv,ht,ag,rg⟩

/-- Every internal count d admits the corresponding state at rank d+1. -/
theorem prefix_total (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rz : Aligned Q e z) (count : rc_count Q e o d) :
    ∀ n, IntrinsicSum Q d e n → ∃ r h, Prefix Q e o z n r h := by
  have group := an_group w
  refine rc_induct count (fun x => ∀ i, IntrinsicSum Q x e i → ∃ p q, Prefix Q e o z i p q) ?_ ?_
  · intro a az i ai
    have ie : i=e := pin (.inl rfl) (group.single ((ag_rows w az am_refl am_refl).mp ai)
      (group.reversible.toProbeSum.zero (ra_origin w) e).1)
    subst i
    obtain ⟨b,ee⟩ := group.reversible.toProbeSum.total e e
    exact ⟨e,b,initial ee⟩
  intro a b _ ih ab i bi
  obtain ⟨p,q,path⟩ := ih b ab
  obtain ⟨y,k,step⟩ := edge_total w rz (prefix_rank w path).2 bi p q
  exact ⟨y,k,advance path step⟩

theorem prefix_last (path : Prefix Q e o z n r h) :
    (n=e ∧ r=e ∧ IntrinsicSum Q e e h) ∨
    ∃ a b c, Prefix Q e o z a b c ∧ Edge Q e o z a b c n r h := by
  let C (i p q : X) := Prefix Q e o z i p q ∧
    ((i=e ∧ p=e ∧ IntrinsicSum Q e e q) ∨
      ∃ a b c, Prefix Q e o z a b c ∧ Edge Q e o z a b c i p q)
  exact (path C (fun _ ee => ⟨initial ee,.inl ⟨rfl,rfl,ee⟩⟩)
    (fun _ _ _ _ _ _ ih step => ⟨advance ih.1 step,.inr ⟨_,_,_,ih.1,step⟩⟩)).2

theorem next_not_one (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (nm : IntrinsicSum Q n e m) : m≠e := by
  intro eq
  subst m
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact pn.2 ((an_group w).cancel (an_swap w nm) (zero e).2 am_refl)

theorem divide_axis (w : rw_marked Q e o f M D P) (pn : ro_positive Q e o n)
    (nv : am_mul Q e o n v r) (rr : Aligned Q e r) : Aligned Q e v := by
  obtain ⟨i,ri,_,_,_,inv,_,_⟩ := am_inverse w (ad_axis w nv) pn.2
  obtain ⟨p,ip,_⟩ := am_total w ri r
  have pv := am_congr w (am_compose w inv nv ip) am_one_left am_refl am_refl
  exact am_closed w (am_move w ip am_refl am_refl pv) rr

/-- Different presentations of a finite calculation have the same
    position and flux at the same rank, in the original names. -/
theorem prefix_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : Prefix Q e o z n r h) :
    Aligned Q e r ∧ Aligned Q e h ∧
    ∀ p q, Prefix Q e o z n p q → p=r ∧ q=h := by
  let C (i x b : X) := Prefix Q e o z i x b ∧ Aligned Q e x ∧ Aligned Q e b ∧
    ∀ p q, Prefix Q e o z i p q → p=x ∧ q=b
  have group := an_group w
  suffices C n r h from this.2
  refine path C ?_ ?_
  · intro b ee
    have rb := an_sum_axis w am_unit am_unit ee
    refine ⟨initial ee,am_unit,rb,?_⟩
    intro p q hp
    rcases prefix_last hp with ⟨_,eq,hq⟩|⟨_,_,_,prev,step⟩
    · exact ⟨eq,pin (rw_exact pin rb) (group.single hq ee)⟩
    exact (next_not_one w (prefix_rank w prev).2 step.1 rfl).elim
  intro i x b j y k ih step
  obtain ⟨old,rx,rb,single⟩ := ih
  have next := advance old step
  have pn := (prefix_rank w old).2
  obtain ⟨ij,a,v,t,g,ja,nv,zv,bt,ag,rg⟩ := step
  have pa := ro_rise w (prefix_rank w next).2.1 (ro_unit w) ja
  have rt := am_closed w zv (divide_axis w pn nv rx)
  have rk := an_sum_axis w rb rt bt
  have ry := an_sum_axis w rx (divide_axis w pa ag rk) rg
  refine ⟨next,ry,rk,?_⟩
  intro p q hp
  rcases prefix_last hp with ⟨eq,_⟩|⟨l,u,d,prev,lj,c,v',t',g',jc,lv,zt,dt,cg,ug⟩
  · exact (next_not_one w pn ij eq).elim
  have li : l=i := pin (rw_exact pin (ad_axis w nv)) (rc_injective w lj ij am_refl)
  subst l
  obtain ⟨ux,db⟩ := single u d prev
  subst u
  subst d
  have vv := (am_cancel w pn.2 lv nv).mpr am_refl
  have tt := am_congr w zt zv am_refl vv
  have qk := group.single ((ag_rows w am_refl tt am_refl).mp dt) bt
  have ax := am_move w cg (group.single jc ja) am_refl qk
  have gg := (am_cancel w pa.2 ax ag).mpr am_refl
  exact ⟨pin (rw_exact pin ry) (group.single ((ag_rows w am_refl gg am_refl).mp ug) rg),
         pin (rw_exact pin rk) qk⟩

#print axioms prefix_total
#print axioms prefix_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
