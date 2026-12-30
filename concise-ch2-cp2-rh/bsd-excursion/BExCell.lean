import BExAt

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The residual affine count c after deleting the chosen directions
    determines which prime power carries the first nonzero coefficient.
    The corner count and the direction count use the same full grid N. -/
def BExCell (Q : X → X → Prop) (e o A B i s : X)
    (V H G : X → X → Prop) (p d : X) : Prop :=
  ∃ c u v N x y, BVTally Q e o A B p V u ∧ BVTally Q e o A B p H v ∧
    BUCount Q e o A B p N ∧ IntrinsicSum Q u i N ∧ IntrinsicSum Q v s N ∧
    IntrinsicSum Q c e u ∧ G p x ∧ IntrinsicSum Q c x p ∧ BSlFirst Q e o G p d y ∧
    ((¬ SameRow Q c p ∧ SameRow Q d p ∧ SameRow Q y x) ∨
      (SameRow Q c p ∧ SameRow Q x o ∧ am_mul Q e o p p d ∧ Smaller Q e o y o))

theorem bex_cell (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (left : BCuList Q e o A B i V) (right : BCuList Q e o A B s H) :
    BVOutside Q e o (fun p => ∀ d y, BSlFirst Q e o G p d y → BExCell Q e o A B i s V H G p d) := by
  have law := bu_reading w hA hB mask
  have layer := law.2.2.2 i G path
  have data := layer.1
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  refine bv_map (bv_join w (bv_keep ((bu_mask w hA hB).2 h mask).1 nh)
    (bv_join w (bcu_loss w hA hB left) (bcu_loss w hA hB right))) ?_
  rintro p hp ⟨keep,dirs,corners⟩ d y first
  obtain ⟨N,grid,_⟩ := (law.2.1 p hp).1
  obtain ⟨u,du,ui⟩ := dirs N grid
  obtain ⟨v,cv,vs⟩ := corners N grid
  obtain ⟨c,ec⟩ := grp.reversible.onto e u
  obtain ⟨x,px⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨t,ep⟩ := plus e p
  obtain ⟨z,ti⟩ := plus t i
  obtain ⟨q,cx⟩ := plus c x
  have nx := layer.2.2.1 p N t z x hp keep grid ep ti px
  have pq := bsg_balance w (an_swap w ec) ui nx ep ti (zero i).2 cx
  have cp := (ag_rows w am_refl am_refl (am_rev ((rc_add_zero w am_refl).mp pq))).mp cx
  refine ⟨c,u,v,N,x,y,du,cv,grid,ui,vs,an_swap w ec,px,cp,first,?_⟩
  rcases first.2.2 with dp|⟨pp,neg,a,pa,ao⟩
  · have yx := am_rev (data.2.2 p d x y hp.1 hp.2.1 (am_rev dp) px first.1)
    exact .inl ⟨fun eq => first.2.1 (am_trans yx (grp.cancel cp (zero c).2 (am_rev eq))),dp,yx⟩
  have xo := am_trans (data.2.2 p p x a hp.1 hp.2.1 am_refl px pa) ao
  exact .inr ⟨(rc_add_zero w xo).mp cp,xo,pp,neg⟩

#print axioms BExCell
#print axioms bex_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
