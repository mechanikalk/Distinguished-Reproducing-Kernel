import BQPBounds

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d k m n s : X}

/-- Each hit has a unique label below b. If each label contributes
    at most two hits, the count is at most 2b. A label in range with
    room for only one hit makes that bound strict. -/
theorem bq_pack (w : rw_marked Q e o f M D P) {H : X → Prop} {V : X → X → Prop}
    (two : IntrinsicSum Q e e n) (hb : rc_count Q e o b) (hk : rc_count Q e o k)
    (bb : IntrinsicSum Q b b d) (read : CountRead Q e o H m a s)
    (one : ∀ t u v, BQSeen Q e o H m t → V t u → V t v → SameRow Q u v)
    (move : ∀ t u v, V t u → SameRow Q u v → V t v)
    (all : ∀ t, BQSeen Q e o H m t → ∃ u, rc_count Q e o u ∧ Smaller Q e o u b ∧ V t u)
    (cap : ∀ u, rc_count Q e o u → Smaller Q e o u b → ∀ F : X → Prop,
      (∀ t, BQSeen Q e o F m t → BQSeen Q e o H m t ∧ V t u) →
      ∀ j l, CountRead Q e o F m j l → Within Q e o j n ∧
        (SameRow Q u k → Smaller Q e o j n)) :
    Within Q e o a d ∧ (Smaller Q e o k b → Smaller Q e o a d) := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  let pack := fun x => Within Q e o x b → ∀ r, IntrinsicSum Q x x r →
    ∀ (F : X → Prop) j l, CountRead Q e o F m j l →
      (∀ t, BQSeen Q e o F m t → BQSeen Q e o H m t) →
      (∀ t, BQSeen Q e o F m t → ∃ u, rc_count Q e o u ∧ Smaller Q e o u x ∧ V t u) →
      Within Q e o j r ∧ (Smaller Q e o k x → Smaller Q e o j r)
  refine rc_induct hb pack ?_ ?_ ⟨o,rc_null am_refl,(zero b).2⟩ d bb H a s read
    (fun _ h => h) all
  · intro x xo _ r xx F j l scan _ labels
    have impossible : ∀ u, rc_count Q e o u → Smaller Q e o u x → False :=
      fun u hu small => read_no_back w small
        ⟨u,hu,(ag_rows w (am_rev xo) am_refl am_refl).mp (zero u).1⟩
    have jo := bqp_empty w scan (fun t seen => by
      obtain ⟨u,hu,small,_⟩ := labels t seen
      exact impossible u hu small)
    have jr := am_trans jo (am_trans (am_rev xo) ((rc_add_zero w xo).mp xx))
    exact ⟨⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr jr⟩,
      fun small => (impossible k hk small).elim⟩
  intro x y hx ih xy yb r yy F j l scan sub labels
  have test : ∀ t, BQSeen Q e o F m t → V t x ∨ ¬ V t x := by
    intro t seen
    obtain ⟨u,_,_,vu⟩ := labels t seen
    rcases hs_row_cases w u x with eq|ne
    · exact .inl (move t u x vu eq)
    exact .inr (fun vx => ne (one t u x (sub t seen) vu vx))
  obtain ⟨a',s',c,h,left,right,ac⟩ := bqp_partition (U := fun t => V t x) w test scan
  have xb := bh_up w ⟨e,count_one w,am_one_live w,xy⟩ yb
  have last := cap x hx xb (fun t => F t ∧ V t x)
    (fun t seen => ⟨sub t ⟨seen.1,seen.2.1,seen.2.2.1,seen.2.2.2.1⟩,seen.2.2.2.2⟩)
    a' s' left
  have prior : ∀ t, BQSeen Q e o (fun t => F t ∧ ¬ V t x) m t → BQSeen Q e o F m t :=
    fun _ seen => ⟨seen.1,seen.2.1,seen.2.2.1,seen.2.2.2.1⟩
  obtain ⟨u,xx⟩ := grp.reversible.toProbeSum.total x x
  have prev := ih (within_trans w ⟨e,count_one w,xy⟩ yb) u xx _ c h right
    (fun t seen => sub t (prior t seen)) (fun t seen => by
      obtain ⟨v,hv,vy,vv⟩ := labels t (prior t seen)
      exact ⟨v,hv,bqp_down w xy vy (fun eq => seen.2.2.2.2 (move t v x vv eq)),vv⟩)
  have both := bqp_join w (an_swap w ac) (bp_grid w xy xy yy xx two) prev.1 last.1
  refine ⟨both.1,fun ky => both.2 ?_⟩
  rcases hs_row_cases w k x with eq|ne
  · exact .inr (last.2 (am_rev eq))
  exact .inl (prev.2 (bqp_down w xy ky ne))

#print axioms bq_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
