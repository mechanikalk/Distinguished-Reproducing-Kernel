import RHRepeatAgreement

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Every nonzero scalar has precisely two square-root rows. -/
theorem repeat_two (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (live : ¬ Origin Q a) :
    ∃ x y, ¬ SameRow Q x y ∧
      ∀ u, am_mul Q e o u u a ↔ SameRow Q x u ∨ SameRow Q y u := by
  obtain ⟨x,_,xx⟩ := rr_root w ra
  have g := an_group w
  obtain ⟨m,em,_⟩ := g.inverse e
  obtain ⟨y,xy,_⟩ := g.inverse x
  have mm := (an_left w em).mpr (an_swap w em)
  have mx := (an_left w em).mpr xy
  have yy := aq_quad w mm xx mx mx am_one_left
  refine ⟨x,y,?_,fun u => ⟨fun uu => ?_,?_⟩⟩
  · intro same
    obtain ⟨t,two⟩ := g.reversible.toProbeSum.total e e
    obtain ⟨_,tx,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) x
    have dbl := ad_right w g two am_one_left am_one_left tx
    have zero := g.single dbl ((ag_rows w am_refl (am_rev same) am_refl).mp xy)
    have xo := ((am_zero w tx).mp zero).resolve_left (ri_two_live w two)
    exact live ((am_is_zero w).mpr ((am_zero w xx).mpr (.inl xo)))
  · rcases rr_square_split w xx uu with row|neg
    · exact .inl row
    exact .inr (g.cancel xy neg am_refl)
  · rintro (row|row)
    · exact am_move w xx row row am_refl
    exact am_move w yy row row am_refl

/-- The branch above a prior label can be read by comparing it
    with the unit. Its tests are equivalent to a single square. -/
theorem repeat_branch (loop : Q e e)
    (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (n : Nat) (ha : UnitStage Q e n a) :
    (∃ v, Contact.Opposite K L u v ∧ hs_match K L a e u v) ↔ am_mul Q e o u u a := by
  have ae := ap_scalar w (repeat_stage_axis n a ha)
  constructor
  · rintro ⟨v,⟨_,_,rev⟩,hit⟩
    have uv := repeat_mirror w k' l' rev
    have value := repeat_resolve w loop n ha ae (hs_match_tables k' l' hit)
    obtain ⟨_,uu,_⟩ := am_total w (am_star_axis w uv) u
    exact am_move w uu am_refl am_refl (ap_unique w (hs_pair_product w uv uu) value)
  intro sq
  obtain ⟨H,G,r,eu,ua⟩ := sq.resolve_left
    (fun z => repeat_live loop n a ha ((am_is_zero w).mpr z.2))
  have hu : UnitStage Q e (Nat.succ n) u := ⟨H,G,a,am_exact w r,eu,ua,ha⟩
  obtain ⟨_,cu⟩ := repeat_stage_cube w loop _ u hu
  obtain ⟨p,v,pe,ep,uv⟩ := repeat_emit w k' cu
  exact ⟨v,⟨p,e,.inl ⟨pe,ep⟩⟩,pair_outputs w k' l' ae (hs_pair_product w uv sq)⟩

/-- Exactly two rows reproduce each earlier comparison with the unit. -/
theorem repeat_children (s : rax_solution Q e K L) (loop : Q e e)
    (n : Nat) (ha : Contact.Stage K L n a) :
    ∃ x y, ¬ Contact.Row Q x y ∧ ∀ u,
      (∃ v, Contact.Opposite K L u v ∧ hs_match K L a e u v) ↔
        Contact.Row Q x u ∨ Contact.Row Q y u := by
  obtain ⟨_,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have h := ((repeat_stages s loop n).1 a).mp ha
  obtain ⟨x,y,ne,cases⟩ := repeat_two w (repeat_stage_axis n a h) (repeat_live loop n a h)
  exact ⟨x,y,ne,fun u => (repeat_branch loop w k' l' n h).trans (cases u)⟩

#print axioms repeat_two
#print axioms repeat_branch
#print axioms repeat_children
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
