import OPRelative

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

/-- One pass over the rows finds the least nonunit generator
    whose multiples contain t. No factorization is used. -/
theorem op_least_image (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (te : ¬ SameRow Q t e) :
    ∃ q, rc_count Q e o q ∧ (¬ SameRow Q q e) ∧ CountDvd Q e o q t ∧
      ∀ r, rc_count Q e o r → (¬ SameRow Q r e) → CountDvd Q e o r t → Within Q e o q r := by
  let Clear (a : X) := ∀ r, rc_count Q e o r → Within Q e o r a →
    CountDvd Q e o r t → SameRow Q r e
  let Found := ∃ q, rc_count Q e o q ∧ (¬ SameRow Q q e) ∧ CountDvd Q e o q t ∧
    ∀ r, rc_count Q e o r → (¬ SameRow Q r e) → CountDvd Q e o r t → Within Q e o q r
  have scan : Found ∨ Clear t := by
    refine rc_induct ht (fun a => Found ∨ Clear a) ?_ ?_
    · intro a ao
      right
      rintro r hr ⟨v,hv,rv⟩ ⟨i,_,ri⟩
      have ro := (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hv)
        ((ag_rows w am_refl am_refl ao).mp rv)).1
      exact (nt ((am_zero w ri).mpr (.inl ro))).elim
    intro a b ha ih ab
    rcases ih with done'|prev
    · exact .inl done'
    have hb := rc_succ ha ab
    have step : (CountDvd Q e o b t → SameRow Q b e) → Clear b := by
      intro pass r hr rb rt
      rcases odd_upper w ab rb with ra|eq
      · exact prev r hr ra rt
      exact am_trans eq (pass (cd_move w rt eq am_refl))
    rcases cd_decide w hb ht with bt|miss
    · rcases hs_row_cases w b e with be|ne
      · exact .inr (step (fun _ => be))
      left
      refine ⟨b,hb,ne,bt,?_⟩
      intro r hr re rt
      obtain ⟨c,hc,nc,ac⟩ := (op_bound w hr ha).resolve_left (fun ra => re (prev r hr ra rt))
      obtain ⟨j,hj,je⟩ := (rc_cases hc).resolve_left nc
      exact ⟨j,hj,bezout_translate w (an_swap w je) ab ac⟩
    exact .inr (step (fun bt => (miss bt).elim))
  exact scan.resolve_right (fun clear => te (clear t ht
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ (cd_self w ht)))

/-- Every nonunit intermediate generator divides t and is no smaller
    than the least generator. It must give the same image. -/
theorem op_first_image (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (te : ¬ SameRow Q t e) :
    ∃ q, rc_count Q e o q ∧ (¬ SameRow Q q o) ∧ CountDvd Q e o q t ∧ CountCover Q e o q ∧
      ∀ r, rc_count Q e o r → (¬ SameRow Q r e) → CountDvd Q e o r t → Within Q e o q r := by
  obtain ⟨q,hq,qe,qt,least⟩ := op_least_image w ht nt te
  have nq : ¬ SameRow Q q o := by
    obtain ⟨_,_,prod⟩ := qt
    exact fun qo => nt ((am_zero w prod).mpr (.inl qo))
  refine ⟨q,hq,nq,qt,⟨count_image_inside w hq,
    fun top => qe ((count_image_top w hq).mp top),?_⟩,least⟩
  intro a ha sub
  rcases hs_row_cases w a e with ae|ne
  · exact .inr ((count_image_top w ha).mpr ae)
  have aq := (count_image_order w hq).mpr sub
  have same := count_bound_antisymm w (divisor_within w ha nq aq) (least a ha ne (cd_trans w aq qt))
  exact .inl (fun {_} h => cd_move w h same am_refl)

#print axioms op_least_image
#print axioms op_first_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
