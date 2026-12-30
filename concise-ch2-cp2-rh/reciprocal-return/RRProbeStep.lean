import RRProbeColumn
import RRSplitLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {h : X} {K W : X → X → X → Prop}

/-- Conservation determines the reading at the unit. Consequently the
    ordered children are the two products, even for a blank parent.
    No column or scalar condition on t is required as input. -/
theorem rr_probe_conserve (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (uv : IntrinsicSum Q u v e) :
    (RRShared Q e o u v x y ∧ IntrinsicSum Q x y t) ↔
      (Aligned Q e t ∧ am_mul Q e o u t x ∧ am_mul Q e o v t y) := by
  constructor
  · rintro ⟨⟨p,px,py⟩,xy⟩
    have rv := az_diff_axis w ru am_unit uv
    have pt := ap_add w px py uv xy
    exact ⟨pt.1,(rr_probe_factor w pt ru).mp px,(rr_probe_factor w pt rv).mp py⟩
  rintro ⟨rt,ux,vy⟩
  obtain ⟨q,_,tq,_⟩ := am_star_total w rt
  exact ⟨⟨q,hs_pair_product w tq ux,hs_pair_product w tq vy⟩,
    ad_right w (an_group w) uv ux vy am_one_left⟩

/-- When the parent is live, even the two row factors are recovered
    from the child observations and their sum. -/
theorem rr_probe_recover (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (uv : IntrinsicSum Q u v e)
    (ra : Aligned Q e a) (ab : IntrinsicSum Q a b e)
    (xy : IntrinsicSum Q x y t) (live : ¬ SameRow Q t o)
    (h₁ : RRShared Q e o u v x y) (h₂ : RRShared Q e o a b x y) :
    SameRow Q u a ∧ SameRow Q v b := by
  obtain ⟨rt,ux,vy⟩ := (rr_probe_conserve w ru uv).mp ⟨h₁,xy⟩
  obtain ⟨_,ax,by'⟩ := (rr_probe_conserve w ra ab).mp ⟨h₂,xy⟩
  exact ⟨(am_cancel w live (aq_comm w ux rt) (aq_comm w ax rt)).mpr am_refl,
    (am_cancel w live (aq_comm w vy rt) (aq_comm w by' rt)).mpr am_refl⟩

/-- Common readback for two actual children is equivalent to alignment
    of the parent. The initial row of the split may be arbitrary. -/
theorem rr_probe_children (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (uv : IntrinsicSum Q u v e) (S : RRSplit Q e o u v h W)
    (ck : rc_count Q e o k) (cj : rc_count Q e o j)
    (ki : IntrinsicSum Q k e i) (jm : IntrinsicSum Q j e m)
    (wt : W k j t) (wx : W i j x) (wy : W k m y) :
    IntrinsicSum Q x y t ∧ (RRShared Q e o u v x y ↔ Aligned Q e t) := by
  obtain ⟨L,R⟩ := S.2 k j t ck cj wt
  have ux := (L i x ki).mp wx
  have vy := (R m y jm).mp wy
  have xy := ad_right w (an_group w) uv ux vy am_one_left
  exact ⟨xy,fun shared => ((rr_probe_conserve w ru uv).mp ⟨shared,xy⟩).1,
    fun rt => ((rr_probe_conserve w ru uv).mpr ⟨rt,ux,vy⟩).1⟩

/-- A complete pair of successor readings. A parent must have at least
    one pair of children. There is no multiplication in this definition. -/
def RRProbeRule (Q : X → X → Prop) (e o u v h : X) (W : X → X → X → Prop) : Prop :=
  (∀ k j t, SameRow Q k o → SameRow Q j o → (W k j t ↔ SameRow Q t h)) ∧
  ∀ k j t, rc_count Q e o k → rc_count Q e o j → W k j t →
    ∀ i m, IntrinsicSum Q k e i → IntrinsicSum Q j e m →
      (∃ x y, W i j x ∧ W k m y) ∧
      ∀ x y, (W i j x ∧ W k m y) ↔ (RRShared Q e o u v x y ∧ IntrinsicSum Q x y t)

theorem rr_probe_rule (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (uv : IntrinsicSum Q u v e) :
    RRProbeRule Q e o u v h W ↔ (Aligned Q e h ∧ RRSplit Q e o u v h W) := by
  have rv := az_diff_axis w ru am_unit uv
  have add := (an_group w).reversible.toProbeSum.total
  constructor
  · intro H
    have base := (H.1 o o h am_refl am_refl).mpr am_refl
    have zero : rc_count Q e o o := rc_null am_refl
    have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    obtain ⟨⟨a,b,wa,wb⟩,law⟩ := H.2 o o h zero zero base e e oe oe
    have rh := ((rr_probe_conserve w ru uv).mp ((law a b).mp ⟨wa,wb⟩)).1
    refine ⟨rh,H.1,?_⟩
    intro k j t ck cj wt
    constructor
    · intro i x ki
      obtain ⟨m,jm⟩ := add j e
      obtain ⟨⟨c,d,wc,wd⟩,next⟩ := H.2 k j t ck cj wt i m ki jm
      have test := fun p q => (next p q).trans (rr_probe_conserve w ru uv)
      obtain ⟨rt,_,vd⟩ := (test c d).mp ⟨wc,wd⟩
      exact ⟨fun wx => ((test x d).mp ⟨wx,wd⟩).2.1,
        fun ux => ((test x d).mpr ⟨rt,ux,vd⟩).1⟩
    intro m y jm
    obtain ⟨i,ki⟩ := add k e
    obtain ⟨⟨c,d,wc,wd⟩,next⟩ := H.2 k j t ck cj wt i m ki jm
    have test := fun p q => (next p q).trans (rr_probe_conserve w ru uv)
    obtain ⟨rt,uc,_⟩ := (test c d).mp ⟨wc,wd⟩
    exact ⟨fun wy => ((test c y).mp ⟨wc,wy⟩).2.2,
      fun vy => ((test c y).mpr ⟨rt,uc,vy⟩).2⟩
  rintro ⟨rh,S⟩
  refine ⟨S.1,?_⟩
  intro k j t ck cj wt i m ki jm
  obtain ⟨_,_,_,_,_,_,gt⟩ := ((rr_split_iff w ru rv).mp S k j t ck cj).mp wt
  have rt := am_closed w gt rh
  obtain ⟨L,R⟩ := S.2 k j t ck cj wt
  obtain ⟨c,uc,_⟩ := am_total w ru t
  obtain ⟨d,vd,_⟩ := am_total w rv t
  refine ⟨⟨c,d,(L i c ki).mpr uc,(R m d jm).mpr vd⟩,?_⟩
  intro x y
  constructor
  · rintro ⟨wx,wy⟩
    exact (rr_probe_conserve w ru uv).mpr ⟨rt,(L i x ki).mp wx,(R m y jm).mp wy⟩
  intro pair
  obtain ⟨_,ux,vy⟩ := (rr_probe_conserve w ru uv).mp pair
  exact ⟨(L i x ki).mpr ux,(R m y jm).mpr vy⟩

#print axioms rr_probe_conserve
#print axioms rr_probe_recover
#print axioms rr_probe_children
#print axioms RRProbeRule
#print axioms rr_probe_rule
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

