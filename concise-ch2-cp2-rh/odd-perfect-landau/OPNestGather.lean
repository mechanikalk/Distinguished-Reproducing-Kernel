import OPNestFresh

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Choose a fresh even scan at each stage. Each new residual
    avoids every nonunit divisor of every previous residual. -/
theorem op_nest_gather {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hb : rc_count Q e o b) (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o) :
    ∃ S v, OPRowProduct Q e o S H v ∧ (∀ p, S p → ∃ q, OPNestEcho Q e o d b H p q) ∧
      ∀ p r q i, S p → S r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
        (¬ SameRow Q p r) → CountCoprime Q e o q i := by
  refine rc_induct hH (fun h => ∃ S v, OPRowProduct Q e o S h v ∧
    (∀ p, S p → ∃ q, OPNestEcho Q e o d b H p q) ∧
    ∀ p r q i, S p → S r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
      (¬ SameRow Q p r) → CountCoprime Q e o q i) ?_ ?_
  · intro h ho
    exact ⟨fun _ => False,e,fun R start _ => start _ _ _ (fun _ h => h) ho am_refl,
      fun _ h => h.elim,fun _ _ _ _ h => h.elim⟩
  rintro h j _ ⟨S,v,old,all,apart⟩ hj
  have hv := (op_row_counts w old).2
  have nv := op_delete_live w old (fun r sr => by
    obtain ⟨_,rd⟩ := all r sr
    exact rd.1.1.2.1)
  obtain ⟨p,q,hit,vp,excludeSmall⟩ := op_nest_fresh w two three four hb hH nH hv
  have sep : ∀ r i s a, S r → OPNestRead Q e o d b r i → SameRow Q s p →
      OPNestRead Q e o d b s a → CountCoprime Q e o i a := by
    rintro r i s a sr ⟨hr,hi,x,c,n,hx,bx,_,xr,xx,ce,ri⟩ sp rd y hy yi ya
    have aq := op_nest_same w two sp rd hit.1
    have nx : ¬ SameRow Q x o := fun xo =>
      read_no_back w bx ⟨b,hb,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
    have ni : ¬ SameRow Q i o := fun io =>
      roc_live w (count_mul w hx hx xx) ce ((am_zero w ri).mpr (.inr io))
    have ix := (op_large w hx nx xx ce hr xr hi ri).1
    have rv := divisor_within w hr.1 nv (op_delete_divides w old r sr)
    obtain ⟨g,hg,_,xg⟩ := xr
    exact excludeSmall y hy (cd_move w ya am_refl aq) (within_trans w (divisor_within w hy ni yi)
      (within_trans w ix (within_trans w ⟨g,hg,xg⟩ rv)))
  obtain ⟨u,_,pv⟩ := cd_mul w hit.1.1.1 hv
  let U := fun r => S r ∨ (SameRow Q r p ∧ ∃ i, OPNestEcho Q e o d b H r i)
  have drop : ∀ r, S r ↔ U r ∧ ¬ SameRow Q r p := by
    intro r
    refine ⟨fun sr => ⟨.inl sr,fun rp => read_no_back w vp ?_⟩,
      fun h => h.1.resolve_right fun u => h.2 u.1⟩
    exact divisor_within w hit.1.1.1 nv (cd_move w (op_delete_divides w old r sr) rp am_refl)
  refine ⟨U,u,op_row_push hit.1.1.1 (.inr ⟨am_refl,q,hit⟩) drop old hj pv,
    fun r h => h.elim (all r) (fun u => u.2),?_⟩
  intro r s i a ur us ri sa rs
  rcases ur with sr|rp <;> rcases us with ss|sp
  · exact apart r s i a sr ss ri sa rs
  · exact sep r i s a sr ri sp.1 sa
  · exact fun y hy yi ya => sep s a r i ss sa rp.1 ri y hy ya yi
  · exact (rs (am_trans rp.1 (am_rev sp.1))).elim

#print axioms op_nest_gather
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
