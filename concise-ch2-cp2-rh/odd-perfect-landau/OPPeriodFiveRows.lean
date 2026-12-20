import OPPeriodFive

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

-- Adapted from the row comparison in abc/AbcRowProduct.lean over the count suppliers.
variable {S T : X → Prop}

/-- Count and multiply a set of rows by removing one whole row at
    each step. The removal order and representatives are unrestricted. -/
def OPRowProduct (Q : X → X → Prop) (e o : X) (S : X → Prop) (m y : X) : Prop :=
  ∀ R : (X → Prop) → X → X → Prop,
    (∀ (U : X → Prop) i x, (∀ a, ¬ U a) → SameRow Q i o → SameRow Q x e → R U i x) →
    (∀ (U V : X → Prop) a i j x z, U a → rc_count Q e o a →
      (∀ b, V b ↔ U b ∧ ¬ SameRow Q b a) →
      R V i x → IntrinsicSum Q i e j → am_mul Q e o a x z → R U j z) →
    R S m y

theorem op_row_push (ha : rc_count Q e o a) (hit : S a)
    (drop : ∀ b, T b ↔ S b ∧ ¬ SameRow Q b a)
    (rest : OPRowProduct Q e o T i x) (ij : IntrinsicSum Q i e j)
    (ax : am_mul Q e o a x z) : OPRowProduct Q e o S j z :=
  fun R base step => step S T a i j x z hit ha drop (rest R base step) ij ax

theorem op_row_counts (w : rw_marked Q e o f M D P) (prod : OPRowProduct Q e o S i x) :
    rc_count Q e o i ∧ rc_count Q e o x := by
  refine prod (fun _ j y => rc_count Q e o j ∧ rc_count Q e o y) ?_ ?_
  · exact fun _ _ _ _ io xe => ⟨rc_null io,count_move w (count_one w) (am_rev xe)⟩
  exact fun _ _ _ _ _ _ _ _ ha _ prev ij ax =>
    ⟨rc_succ prev.1 ij,count_mul w ha prev.2 ax⟩

theorem op_row_induct (prod : OPRowProduct Q e o S i x)
    (R : (X → Prop) → X → X → Prop)
    (base : ∀ (U : X → Prop) j y, (∀ a, ¬ U a) → SameRow Q j o → SameRow Q y e → R U j y)
    (step : ∀ (U V : X → Prop) a j k y z, U a → rc_count Q e o a →
      (∀ b, V b ↔ U b ∧ ¬ SameRow Q b a) →
      OPRowProduct Q e o V j y → R V j y → IntrinsicSum Q j e k →
      am_mul Q e o a y z → R U k z) : R S i x := by
  refine (prod (fun U j y => OPRowProduct Q e o U j y ∧ R U j y) ?_ ?_).2
  · intro U j y empty jo ye
    exact ⟨fun _ start _ => start U j y empty jo ye,base U j y empty jo ye⟩
  intro U V a j k y z hit ha drop prev jk ay
  exact ⟨op_row_push ha hit drop prev.1 jk ay,step U V a j k y z hit ha drop prev.1 prev.2 jk ay⟩

theorem op_row_empty (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S i x) (io : SameRow Q i o) : SameRow Q x e := by
  refine op_row_induct prod (fun _ j y => SameRow Q j o → SameRow Q y e)
    (fun _ _ _ _ _ ye _ => ye) ?_ io
  intro _ _ _ _ _ _ _ _ _ _ prev _ jk _ ko
  exact (roc_live w (op_row_counts w prev).1 jk ko).elim

/-- The removed row can be prescribed after the product is known.
    Interchange the first two removals when their rows differ. -/
theorem op_row_strip (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S i x) (hit : S b) (hb : rc_count Q e o b) :
    ∃ (T : X → Prop) (j y : X), (∀ a, T a ↔ S a ∧ ¬ SameRow Q a b) ∧
      OPRowProduct Q e o T j y ∧ IntrinsicSum Q j e i ∧ am_mul Q e o b y x := by
  refine op_row_induct prod (fun U k z => U b →
    ∃ (V : X → Prop) (j y : X), (∀ a, V a ↔ U a ∧ ¬ SameRow Q a b) ∧
      OPRowProduct Q e o V j y ∧ IntrinsicSum Q j e k ∧ am_mul Q e o b y z)
      (fun _ _ _ empty _ _ h => (empty b h).elim) ?_ hit
  intro U V a j k y z ha ca drop prev ih jk ay ub
  rcases hs_row_cases w b a with ba|diff
  · refine ⟨V,j,y,?_,prev,jk,am_move w ay (am_rev ba) am_refl am_refl⟩
    intro q
    exact (drop q).trans ⟨fun h => ⟨h.1,fun qb => h.2 (am_trans qb ba)⟩,
      fun h => ⟨h.1,fun qa => h.2 (am_trans qa (am_rev ba))⟩⟩
  obtain ⟨W,l,t,del,old,lj,bt⟩ := ih ((drop b).mpr ⟨ub,diff⟩)
  have ht := (op_row_counts w old).2
  obtain ⟨v,_,av⟩ := cd_mul w ca ht
  have vb := am_compose w av (aq_comm w bt (cd_axis w ht)) ay
  refine ⟨fun q => U q ∧ ¬ SameRow Q q b,j,v,fun _ => Iff.rfl,?_,jk,
    aq_comm w vb (cd_axis w hb)⟩
  refine op_row_push ca ⟨ha,fun ab => diff (am_rev ab)⟩ ?_ old lj av
  intro q
  exact (del q).trans ⟨fun h => ⟨⟨((drop q).mp h.1).1,h.2⟩,((drop q).mp h.1).2⟩,
    fun h => ⟨(drop q).mpr ⟨h.1.1,h.2⟩,h.1.2⟩⟩

#print axioms OPRowProduct
#print axioms op_row_push
#print axioms op_row_counts
#print axioms op_row_induct
#print axioms op_row_empty
#print axioms op_row_strip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
