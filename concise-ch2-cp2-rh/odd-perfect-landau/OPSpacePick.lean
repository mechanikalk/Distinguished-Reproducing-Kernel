import OPSpacePickPush

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

variable {S : X → Prop} {A : X → X → Prop} {J T U : X}

/-- Select h marks sharing no label on distinct rows. At a pivot
    with fewer than k neighbors keep the pivot and discard its neighbors.
    Otherwise remove the pivot and strip k shared factors from U.
    Either operation decreases the number of remaining rows. -/
theorem op_space_pick (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o J) (hd : rc_count Q e o k) (nd : ¬ SameRow Q k o)
    (pow : rpow_at Q e o J k x) (hh : rc_count Q e o h)
    (prod : OPRowProduct Q e o S n u) (scale : am_mul Q e o h k a)
    (sum : IntrinsicSum Q a T b) (enough : Within Q e o b n)
    (budget : rpow_at Q e o x T y) (hu : rc_count Q e o U) (nu : ¬ SameRow Q U o)
    (bound : Smaller Q e o U y)
    (big : ∀ p c, S p → A p c → rc_count Q e o c ∧ Smaller Q e o J c)
    (thin : ∀ p r s c d, S p → S r → S s → (¬ SameRow Q p r) →
      (¬ SameRow Q p s) → (¬ SameRow Q r s) → A p c → A r c → A s d →
      CountCoprime Q e o c d)
    (all : ∀ r s c, S r → S s → (¬ SameRow Q r s) → A r c → A s c → CountDvd Q e o c U)
    (test : ∀ p q, S p → S q → (¬ SameRow Q p q) →
      (∃ c, A p c ∧ A q c) ∨ ¬ ∃ c, A p c ∧ A q c) :
    ∃ R v, OPRowProduct Q e o R h v ∧ (∀ p, R p → S p) ∧
      ∀ p q c, R p → R q → (¬ SameRow Q p q) → A p c → ¬ A q c := by
  refine row_count_descent w (fun n => ∀ (B : X → Prop) h u a T b y U,
    (∀ p, B p → S p) → rc_count Q e o h → OPRowProduct Q e o B n u →
    am_mul Q e o h k a → IntrinsicSum Q a T b → Within Q e o b n →
    rpow_at Q e o x T y → rc_count Q e o U → (¬ SameRow Q U o) → Smaller Q e o U y →
    (∀ r s c, B r → B s → (¬ SameRow Q r s) → A r c → A s c → CountDvd Q e o c U) →
    ∃ R v, OPRowProduct Q e o R h v ∧ (∀ p, R p → B p) ∧
      ∀ p q c, R p → R q → (¬ SameRow Q p q) → A p c → ¬ A q c)
    ?_ (op_row_counts w prod).1 S h u a T b y U (fun _ hit => hit) hh prod scale sum enough
    budget hu nu bound all
  intro n _ ih B h u a T b y U sub hh prod scale sum enough budget hu nu bound all
  rcases rc_cases hh with ho|⟨i,hi,ie⟩
  · exact ⟨fun _ => False,e,fun _ start _ => start _ _ _ (fun _ hit => hit) ho am_refl,
      fun _ hit => hit.elim,fun _ _ _ hit => hit.elim⟩
  have nn : ¬ SameRow Q n o := by
    intro no
    obtain ⟨g,hg,ag⟩ := within_trans w (show Within Q e o a b from ⟨T,rpow_count budget,sum⟩) enough
    exact aq_live w scale (roc_live w hi ie) nd
      (ro_proper w (roc_nonnegative w (count_mul w hh hd scale)) (roc_nonnegative w hg)
        ((ag_rows w am_refl am_refl no).mp ag)).1
  obtain ⟨p,C,m,v,bp,hp,drop,rest,mn⟩ := op_space_pick_head prod nn
  have cut : ∀ q, C q → B q ∧ ¬ SameRow Q q p := fun q cq => (drop q).mp cq
  let clash : X → Prop := fun q => ∃ c, A p c ∧ A q c
  have split : ∀ q, C q → clash q ∨ ¬ clash q := fun q cq =>
    test p q (sub p bp) (sub q (cut q cq).1) (fun pq => (cut q cq).2 (am_rev pq))
  obtain ⟨H,L,j,l,r,s,jl,near,far,left,right⟩ :=
    op_crowd_split (A := clash) (B := fun q => ¬ clash q) w rest split
  have hj' := (op_row_counts w near).1
  rcases op_bound w hd hj' with kj|jk
  · obtain ⟨P,z,part,keep⟩ := op_crowd_trim w hd near kj
    obtain ⟨V,G,hv,nv,_,gv,xg,away⟩ := op_space_strip (A := A) w hj pow bp part
      (fun q pq => cut q (left q (keep q pq)).1)
      (fun q pq => (left q (keep q pq)).2)
      (fun q c bq => big q c (sub q bq))
      (fun p q r c d bp bq br => thin p q r c d (sub p bp) (sub q bq) (sub r br))
      hu nu all
    obtain ⟨t,z',c,xt,vz,at',cm⟩ := op_space_pick_high w (op_period_power_count w hj pow)
      sum enough budget hu nu bound hv gv xg mn
    obtain ⟨R,v',rows,sel,free⟩ := ih m (op_row_counts w rest).1
      ⟨e,count_one w,am_one_live w,mn⟩ C h v a t c z' V (fun q cq => sub q (cut q cq).1)
      hh rest scale at' cm xt hv nv vz
      (fun q r c cq cr => away q r c (cut q cq).1 (cut r cr).1 (cut q cq).2 (cut r cr).2)
    exact ⟨R,v',rows,fun q rq => (cut q (sel q rq)).1,free⟩
  obtain ⟨a',b',ik,at',bl,ln⟩ := op_space_pick_low w hd hi ie scale sum enough mn jl hj' jk
  have keep : ∀ q, L q → B q ∧ ¬ SameRow Q q p := fun q lq => cut q (right q lq).1
  obtain ⟨R,v',rows,sel,free⟩ := ih l (op_row_counts w far).1 ln L i s a' T b' y U
    (fun q lq => sub q (keep q lq).1) hi far ik at' bl budget hu nu bound
    (fun q r c lq lr => all q r c (keep q lq).1 (keep r lr).1)
  exact op_space_pick_push (A := A) w hp bp ie rows (fun q rq =>
    ⟨(keep q (sel q rq)).1,(keep q (sel q rq)).2,(right q (sel q rq)).2⟩) free

#print axioms op_space_pick
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
