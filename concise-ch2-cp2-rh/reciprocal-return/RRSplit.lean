import RHCutTerm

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

variable {K L W : X → X → X → Prop} {g l k' j' h' : X}

/-- Complete, row-valued successor laws on the two count axes. The
    base is a parameter here. Neither the square nor conservation is
    part of these laws. No conditions are imposed outside the counts. -/
def RRSplit (Q : X → X → Prop) (e o u v h : X) (W : X → X → X → Prop) : Prop :=
  (∀ k j t, SameRow Q k o → SameRow Q j o → (W k j t ↔ SameRow Q t h)) ∧
  (∀ k j t, rc_count Q e o k → rc_count Q e o j → W k j t →
    (∀ k' y, IntrinsicSum Q k e k' → (W k' j y ↔ am_mul Q e o u t y)) ∧
    (∀ j' y, IntrinsicSum Q j e j' → (W k j' y ↔ am_mul Q e o v t y)))

/-- The general product (u^k v^j) h, with all witnesses local.
    The scalar acts on the left, so even h need not lie on the axis. -/
def RRSplitPower (Q : X → X → Prop) (e o u v h k j t : X) : Prop :=
  ∃ a b g, rpow_at Q e o u k a ∧ rpow_at Q e o v j b ∧
    am_mul Q e o a b g ∧ am_mul Q e o g h t

theorem rr_power_total (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rv : Aligned Q e v)
    (ck : rc_count Q e o k) (cj : rc_count Q e o j) :
    ∃ t, RRSplitPower Q e o u v h k j t := by
  obtain ⟨a,ra,uk,_⟩ := rpow_total w ru ck
  obtain ⟨b,rb,vj,_⟩ := rpow_total w rv cj
  obtain ⟨g,ab,_⟩ := am_total w ra b
  obtain ⟨t,gh,_⟩ := am_total w (am_closed w ab rb) h
  exact ⟨t,a,b,g,uk,vj,ab,gh⟩

theorem rr_power_unique (w : rw_marked Q e o f M D P)
    (left : RRSplitPower Q e o u v h k j t) (right : RRSplitPower Q e o u v h k j s) :
    SameRow Q t s := by
  obtain ⟨a,b,g,uk,vj,ab,gh⟩ := left
  obtain ⟨A,B,G,Uk,Vj,AB,Gh⟩ := right
  exact am_congr w gh Gh (am_congr w ab AB (rpow_unique w uk Uk) (rpow_unique w vj Vj)) am_refl

theorem rr_power_step (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (forward : ∀ y, am_mul Q e o a t y → RRSplitPower Q e o u v h k j y) :
    ∀ y, RRSplitPower Q e o u v h k j y ↔ am_mul Q e o a t y := by
  intro y
  refine ⟨?_,forward y⟩
  intro out
  obtain ⟨z,az,_⟩ := am_total w ra t
  exact am_move w az am_refl am_refl (rr_power_unique w (forward z az) out)

/-- Every initial row works, including zero. No division by
    either successor factor or by the initial value is used. -/
theorem rr_power_split (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rv : Aligned Q e v) :
    RRSplit Q e o u v h (RRSplitPower Q e o u v h) := by
  constructor
  · intro k j t ko jo
    have atH : RRSplitPower Q e o u v h k j h :=
      ⟨e,e,e,rpow_null ru ko am_refl,rpow_null rv jo am_refl,am_one_left,am_one_left⟩
    refine ⟨fun term => rr_power_unique w term atH,?_⟩
    intro th
    exact ⟨e,e,e,rpow_null ru ko am_refl,rpow_null rv jo am_refl,am_one_left,
      am_move w am_one_left am_refl am_refl (am_rev th)⟩
  · intro k j t _ _ term
    obtain ⟨a,b,g,uk,vj,ab,gh⟩ := term
    constructor
    · intro r y sr
      refine rr_power_step (t:=t) w ru ?_ y
      intro z uz
      obtain ⟨p,ug,_⟩ := am_total w ru g
      obtain ⟨x,ua,_⟩ := am_total w ru a
      exact ⟨x,b,p,rpow_succ uk sr ua,vj,am_compose w ua ab ug,am_compose w ug gh uz⟩
    · intro r y sr
      refine rr_power_step (t:=t) w rv ?_ y
      intro z vz
      obtain ⟨p,vg,_⟩ := am_total w rv g
      obtain ⟨x,vb,_⟩ := am_total w rv b
      have xa := am_compose w vb (aq_comm w ab (rpow_axis w vj)) vg
      exact ⟨a,x,p,uk,rpow_succ vj sr vb,aq_comm w xa (rpow_axis w uk),am_compose w vg gh vz⟩

/-- Classification on all count pairs by two nested count inductions.
    Arbitrary candidate graphs need no separate totality assumption. -/
theorem rr_split_iff (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rv : Aligned Q e v) :
    RRSplit Q e o u v h W ↔ ∀ k j t, rc_count Q e o k → rc_count Q e o j →
      (W k j t ↔ RRSplitPower Q e o u v h k j t) := by
  have rhs := rr_power_split (h:=h) w ru rv
  constructor
  · intro S k j t ck cj
    suffices eq : ∀ y, W k j y ↔ RRSplitPower Q e o u v h k j y from eq t
    refine rc_induct ck (fun i => ∀ y, W i j y ↔ RRSplitPower Q e o u v h i j y) ?_ ?_
    · intro z zo
      refine rc_induct cj (fun l => ∀ y, W z l y ↔ RRSplitPower Q e o u v h z l y) ?_ ?_
      · intro p po y
        exact (S.1 z p y zo po).trans (rhs.1 z p y zo po).symm
      · intro i m ci ih im y
        have cz : rc_count Q e o z := rc_null zo
        obtain ⟨s,pr⟩ := rr_power_total (h:=h) w ru rv cz ci
        exact ((S.2 z i s cz ci ((ih s).mpr pr)).2 m y im).trans
          ((rhs.2 z i s cz ci pr).2 m y im).symm
    · intro i m ci ih im y
      obtain ⟨s,pr⟩ := rr_power_total (h:=h) w ru rv ci cj
      exact ((S.2 i j s ci cj ((ih s).mpr pr)).1 m y im).trans
        ((rhs.2 i j s ci cj pr).1 m y im).symm
  · intro H
    constructor
    · intro k j t ko jo
      exact (H k j t (rc_null ko) (rc_null jo)).trans (rhs.1 k j t ko jo)
    · intro k j t ck cj hy
      have old := rhs.2 k j t ck cj ((H k j t ck cj).mp hy)
      exact ⟨fun i y ik => (H i j y (rc_succ ck ik) cj).trans (old.1 i y ik),
        fun m y jm => (H k m y ck (rc_succ cj jm)).trans (old.2 m y jm)⟩

theorem rr_split_total (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rv : Aligned Q e v)
    (S : RRSplit Q e o u v h W) (ck : rc_count Q e o k) (cj : rc_count Q e o j) :
    ∃ t, W k j t ∧ ∀ s, W k j s → SameRow Q s t := by
  obtain ⟨t,term⟩ := rr_power_total (h:=h) w ru rv ck cj
  have eq := (rr_split_iff w ru rv).mp S
  exact ⟨t,(eq k j t ck cj).mpr term,fun s wt => rr_power_unique w ((eq k j s ck cj).mp wt) term⟩

/-- Conservation follows for *every* initial row if u and v add to one. -/
theorem rr_split_add (w : rw_marked Q e o f M D P) (uv : IntrinsicSum Q u v e)
    (S : RRSplit Q e o u v h W) (ck : rc_count Q e o k) (cj : rc_count Q e o j)
    (ik : IntrinsicSum Q k e i) (mj : IntrinsicSum Q j e m)
    (wt : W k j t) (wx : W i j x) (wy : W k m y) : IntrinsicSum Q x y t :=
  ad_right w (an_group w) uv (((S.2 k j t ck cj wt).1 i x ik).mp wx)
    (((S.2 k j t ck cj wt).2 m y mj).mp wy) am_one_left

#print axioms RRSplit
#print axioms RRSplitPower
#print axioms rr_power_total
#print axioms rr_power_unique
#print axioms rr_power_step
#print axioms rr_power_split
#print axioms rr_split_iff
#print axioms rr_split_total
#print axioms rr_split_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
