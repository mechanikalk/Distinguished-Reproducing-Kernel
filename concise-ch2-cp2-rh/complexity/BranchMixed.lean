import BranchFeedback

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

/-- Same-view tables themselves supply live inputs. Conversely, testing
    the return at the unit row of a table is sufficient to recover the
    entire table by self-composition. -/
theorem branch_lift (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) :
    let returns := fun x T =>
      (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
    ∃ x, Contact.A Q e x ∧ ¬ Origin Q x ∧ (∀ i, R e i ↔ Q x i) ∧
      ∀ T, returns x T ↔ root R T := by
  intro returns root
  obtain ⟨x,ex,map⟩ := branch_scale w r
  have axis := frame_direction.mpr (ad_axis w ((map e x).mp ex))
  obtain ⟨i,hit⟩ := (branch_identify w ee r).1
  have live : ¬ Origin Q x := fun z => z i ((ex i).mp hit)
  refine ⟨x,axis,live,ex,?_⟩
  intro T
  refine (branch_local w axis live T).trans ⟨?_,?_⟩
  · rintro ⟨s,h⟩
    exact ⟨s,(branch_same_scale w (views_product w.1 s s) r h ex).mpr am_refl⟩
  exact fun h => ⟨h.1,fun i => (h.2 e i).trans (ex i)⟩

/-- A comparison absent when the two copies are tied together. Use two
    independently admitted tables. Equal choices recover the input and
    different choices give exactly its composition with the other face. -/
theorem branch_mixed (w : rw_marked Q e o f M D P)
    (row : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (r : SameViews Q R) (ex : ∀ i, R e i ↔ Q x i) (live : ¬ Origin Q x)
    (s : SameViews Q S) (ss : ∀ i j, ReadThrough Q S S i j ↔ R i j)
    (h : SameViews Q T) (tt : ∀ i j, ReadThrough Q T T i j ↔ R i j) :
    ((∀ i j, ReadThrough Q S T i j ↔ R i j) ↔ (∀ i j, S i j ↔ T i j)) ∧
    ((∀ i j, ReadThrough Q S T i j ↔ ReadThrough Q R (Links K) i j) ↔
      ¬ (∀ i j, S i j ↔ T i j)) := by
  obtain ⟨a,ea,ma⟩ := branch_scale w s
  obtain ⟨b,eb,mb⟩ := branch_scale w h
  have aa := (ma a x).mp (fun i =>
    (views_through s ea).symm.trans ((ss e i).trans (ex i)))
  have bb := (mb b x).mp (fun i =>
    (views_through h eb).symm.trans ((tt e i).trans (ex i)))
  have nz : ¬ SameRow Q x o := fun z => live ((am_is_zero w).mpr z)
  have nb : ¬ SameRow Q b o := fun z => nz ((am_zero w bb).mpr (.inl z))
  obtain ⟨c,ba,_⟩ := am_total w (ad_axis w bb) a
  have ec := branch_product w h ea eb ba
  have eq := branch_same_scale w s h ea eb
  have st := views_product w.1 s h
  have tests := branch_same_scale w st r ec ex
  have agree : (∀ i j, ReadThrough Q S T i j ↔ R i j) ↔ (∀ i j, S i j ↔ T i j) :=
    tests.trans ((am_cancel w nb ba bb).symm.trans eq.symm)
  obtain ⟨y,xy,_⟩ := (an_group w).inverse x
  have k := branch_compact w row
  have ey := fun i => (views_through k ex).trans ((row x y).mp xy i)
  have neg := branch_same_scale w st (views_product w.1 r k) ec ey
  refine ⟨agree,⟨?_,?_⟩⟩
  · intro flipped same
    exact nz ((an_fixed w xy).mp (am_trans (am_rev (tests.mp (agree.mpr same))) (neg.mp flipped)))
  intro diff
  have ab := (rr_square_split w aa bb).resolve_left (fun same => diff (eq.mpr same))
  have xc := ad_right w (an_group w) ab aa ba am_zero_left
  exact neg.mpr (an_unique w xc xy)

/-- Every passing table extends, and every lifted table verifies back
    to the same one. For existence follow one witness of the original
    return at each step. No partition or indexing of the alternatives
    is used to obtain that witness. -/
theorem branch_path (w : rw_marked Q e o f M D P) (ee : Q e e)
    (two : IntrinsicSum Q e e t)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let stage := fun d x (T : X → X → Prop) =>
      SameViews Q T ∧ ∃ a, (∀ i, T e i ↔ Q a i) ∧ rpow_at Q e o a d x
    (∀ d m, rc_count Q e o d → IntrinsicSum Q d d m → ∀ x R,
      stage d x R ↔ ∃ T, stage m x T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j) ∧
    ∀ n d, rpow_at Q e o t n d → ∀ x, Contact.A Q e x → ¬ Origin Q x →
      ∃ T, stage d x T := by
  intro stage
  obtain ⟨_,_,step⟩ := branch_feedback w two
  have move {d x : X} {R S : X → X → Prop} (r : stage d x R) (same : ∀ i j, R i j ↔ S i j) :
      stage d x S := by
    obtain ⟨h,a,ea,ax⟩ := r
    exact ⟨views_congr h same,a,fun i => (same e i).symm.trans (ea i),ax⟩
  have extend (d m : X) (hd : rc_count Q e o d) (dd : IntrinsicSum Q d d m)
      (x : X) (R : X → X → Prop) :
      stage d x R ↔ ∃ T, stage m x T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j := by
    constructor
    · intro prior
      obtain ⟨y,axis,_,_,test⟩ := branch_lift w ee prior.1
      obtain ⟨T,ret⟩ := supply y axis
      obtain ⟨s,eq⟩ := (test T).mp ret
      exact ⟨T,(step d m hd dd x T).mpr ⟨s,move prior (fun i j => (eq i j).symm)⟩,eq⟩
    rintro ⟨T,r,eq⟩
    exact move ((step d m hd dd x T).mp r).2 eq
  refine ⟨extend,?_⟩
  intro n d power
  suffices yes : rc_count Q e o d ∧ ∀ x, Contact.A Q e x → ¬ Origin Q x → ∃ T, stage d x T
    from yes.2
  refine rpow_induct power (fun _ m => rc_count Q e o m ∧
    ∀ x, Contact.A Q e x → ¬ Origin Q x → ∃ T, stage m x T) ?_ ?_
  · intro _ m _ me
    have he : rc_count Q e o e :=
      rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
    refine ⟨branch_count_row w he (am_rev me),?_⟩
    intro x axis live
    have ax := frame_direction.mp axis
    obtain ⟨H,J,pair,ex⟩ := (ra_axis w ax).resolve_left (fun h => live ((am_is_zero w).mpr h))
    obtain ⟨T,r,map,_⟩ := views_table w.1 (repeat_paired.mpr pair)
    exact ⟨T,r,x,map e x ex,rpow_move w (rpow_one w ax) am_refl (am_rev me) am_refl⟩
  intro _ _ k m _ ih _ prod
  have kk := ad_right w (an_group w) two am_one_left am_one_left prod
  refine ⟨branch_add w ih.1 ih.1 kk,?_⟩
  intro x axis live
  obtain ⟨R,prior⟩ := ih.2 x axis live
  obtain ⟨T,h,_⟩ := (extend k m ih.1 kk x R).mp prior
  exact ⟨T,h⟩

#print axioms branch_lift
#print axioms branch_mixed
#print axioms branch_path
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
