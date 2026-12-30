import HYTerms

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
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C E Y Z : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- The empty sum already lies in the core. Both weights are blank. -/
theorem hy_empty (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N) :
    ∃ W, HYSum Q e o F R N (fun _ x => x = o) W ∧ HTPair Q e o F W W o ∧
      HTPair Q e o F W N o := by
  let T : X × (α → X) := (o,fun _ => o)
  have valid : HTValid Q e (T,T) := ⟨am_null w,am_null w⟩
  have blank : ∀ B t, HTPair Q e o F (T,T) B t → SameRow Q t o := by
    rintro B t ⟨_,_,p,q,pq⟩
    exact am_trans (am_rev ((rc_add_zero w (ht_read_zero w q (.inl am_refl))).mp pq))
      (ht_read_zero w p (.inl am_refl))
  obtain ⟨_,tt⟩ := ht_pair_total w idx valid valid
  obtain ⟨_,tn⟩ := ht_pair_total w idx valid (ho_valid seed)
  refine ⟨(T,T),⟨hy_keep (a:=o) w idx (hm_seed_core seed) valid ?_,?_⟩,
    hw_rows w tt (blank _ _ tt),hw_rows w tn (blank _ _ tn)⟩
  · exact fun _ _ _ _ _ ty => am_move w am_zero_left am_refl am_refl (am_rev (blank _ _ ty))
  intro B _
  refine ⟨⟨o,rfl⟩,?_⟩
  rintro _ _ tb rfl
  exact blank _ _ tb

/-- A distinct mode is perpendicular to the entire sum, regardless
    of the representatives chosen for the preceding terms. -/
theorem hy_away (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (sum : IndexSum Q o S G) (prev : HYSum Q e o F R N G W)
    (diff : ∀ g, S g → ¬ SameRow Q g h)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (part : HWPart Q e o F N U B) : HTPair Q e o F W B o := by
  obtain ⟨_,wb⟩ := ht_pair_total w idx (ho_valid prev.1.1) part.1
  obtain ⟨_,t⟩ := (prev.2 B part.1).1
  refine hw_rows w wb (am_trans ((prev.2 B part.1).2 _ _ wb t) ?_)
  refine sum (fun S G => (∀ g, S g → ¬ SameRow Q g h) →
    ∀ x, G (HYTerm Q e o F R N B) x → SameRow Q x o) ?_ ?_ diff _ t
  · rintro _ _ rfl
    exact am_refl
  rintro S G i ih _ away x ⟨_,_,old,⟨_,_,_,other,left,cb⟩,last⟩
  have bo := hw_orthogonal w idx (hk_full w idx (hm_full w idx other)).1
    (hk_full w idx (hm_full w idx ev)).1 (away i (.inr rfl)) left part cb
  exact am_trans (am_rev ((rc_add_zero w bo).mp last)) (ih (fun g sg => away g (.inl sg)) _ old)

/-- The diagonal and the test against the seed stay equal under insertion. -/
theorem hy_diagonal (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (rw : HTValid Q e W) (rb : HTValid Q e B) (ry : HTValid Q e Y) (rn : HTValid Q e N)
    (plus : HYPlus Q e o F W B Y) (off : HTPair Q e o F W B o)
    (ww : HTPair Q e o F W W m) (wn : HTPair Q e o F W N m)
    (bb : HTPair Q e o F B B r) (bn : HTPair Q e o F B N r)
    (mr : IntrinsicSum Q m r s) : HTPair Q e o F Y Y s ∧ HTPair Q e o F Y N s := by
  obtain ⟨_,bw⟩ := ht_pair_total w idx rb rw
  obtain ⟨_,wy⟩ := ht_pair_total w idx rw ry
  obtain ⟨_,by'⟩ := ht_pair_total w idx rb ry
  obtain ⟨_,yy⟩ := ht_pair_total w idx ry ry
  obtain ⟨_,yn⟩ := ht_pair_total w idx ry rn
  have bo := (aq_star_zero w (ht_pair_star w idx off bw)).mpr am_refl
  have wm := (rc_add_zero w am_refl).mp (hy_right w idx rw rb ry plus rw ww off wy)
  have br := (rc_add_zero w bo).mp (an_swap w (hy_right w idx rw rb ry plus rb bw bb by'))
  exact ⟨hw_rows w yy ((an_group w).single (plus _ ry _ _ _ wy by' yy)
      ((ag_rows w wm br am_refl).mp mr)),
    hw_rows w yn ((an_group w).single (plus _ rn _ _ _ wn bn yn) mr)⟩

#print axioms hy_empty
#print axioms hy_away
#print axioms hy_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
