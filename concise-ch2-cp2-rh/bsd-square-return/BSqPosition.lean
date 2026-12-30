import BGbReturn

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

/-- Construct both readings on the grid before choosing a fresh pair. -/
theorem bsq_base (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (list : BCeList Q e o r k F) :
    ∃ a s, BARead Q e o A B p F a s := by
  obtain ⟨_,⟨m,_,_,pp,grid,_⟩,_⟩ := bu_count w (be_integer w ar) (be_integer w br) hp
  obtain ⟨_,_,test⟩ := bce_marks w hr hp wide pp list
  obtain ⟨_,a,_,s,_,rest,_⟩ := bqt_split (C:=BVMarked Q e o p F) w grid (fun t _ => test t)
  exact ⟨a,s,m,pp,rest⟩

/-- A fresh actual pair in this box removes exactly its one cell.
    Earlier marks in the box need not be points. -/
theorem bsq_delete (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (list : BCeList Q e o r k F) (lt : BCeIn Q e o r x y)
    (point : BUPoint Q e o A B x y) (fresh : BCuFresh Q F x y)
    (base : BARead Q e o A B p F a s) :
    ∃ b t i, BARead Q e o A B p (BVInsert Q F x y) b t ∧
      BVCell Q e o p x y i ∧ IntrinsicSum Q b e a ∧ IntrinsicSum Q t i s := by
  obtain ⟨m,pp,read⟩ := base
  obtain ⟨i,hi,ni,im,cell⟩ := bce_seen w hp wide pp lt
  have seen : BQSeen Q e o (BVLeft Q e o A B p F) m i := by
    refine ⟨hi,ni,im,(bce_hit w hr ar br hp wide lt cell).mpr point,?_⟩
    rintro ⟨u,v,old,other⟩
    have same := bce_same w hp hr wide lt (bce_member w list old) cell other
    exact fresh u v old same.1 same.2
  obtain ⟨b,t,rest,be,ti⟩ := ba_take w read (fun _ _ => bv_left_move w) seen
  exact ⟨b,t,i,⟨m,pp,bv_scan rest (bv_cut w hp pp cell)⟩,cell,be,ti⟩

/-- One wide grid works for the entire box. After deleting either
    fresh point from the same set, the counts agree and the remaining
    sums agree exactly when both coordinates agree. -/
theorem bsq_position (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (list : BCeList Q e o r k F) (lt : BCeIn Q e o r x y) (rt : BCeIn Q e o r u v)
    (point : BUPoint Q e o A B x y) (fresh : BCuFresh Q F x y)
    (other : BUPoint Q e o A B u v) (new : BCuFresh Q F u v)
    (base : BARead Q e o A B p F a s)
    (left : BARead Q e o A B p (BVInsert Q F x y) b t)
    (right : BARead Q e o A B p (BVInsert Q F u v) c z) :
    SameRow Q b c ∧ (SameRow Q t z ↔ SameRow Q x u ∧ SameRow Q y v) := by
  obtain ⟨_,_,i,l,one,be,ti⟩ := bsq_delete w hr ar br hp wide list lt point fresh base
  obtain ⟨_,_,j,h',two,ce,zj⟩ := bsq_delete w hr ar br hp wide list rt other new base
  obtain ⟨bb,tt⟩ := ba_single w left l
  obtain ⟨cc,zz⟩ := ba_single w right h'
  have grp := an_group w
  have ti' := (ag_rows w tt am_refl am_refl).mpr ti
  have zj' := (ag_rows w zz am_refl am_refl).mpr zj
  refine ⟨am_trans bb (am_trans (rc_injective w be ce am_refl) (am_rev cc)),?_⟩
  constructor
  · intro tz
    have ij := grp.cancel ((ag_rows w tz am_refl am_refl).mp ti') zj' am_refl
    exact bce_same w hp hr wide lt rt (bv_cell_move w one am_refl am_refl ij) two
  · rintro ⟨xu,yv⟩
    obtain ⟨_,_,pp⟩ := cd_mul w hp.1 hp.1
    have ij := bv_cell_same w hp pp (bv_cell_move w one xu yv am_refl) two
    exact grp.cancel (an_swap w ((ag_rows w am_refl ij am_refl).mp ti')) (an_swap w zj') am_refl

#print axioms bsq_base
#print axioms bsq_delete
#print axioms bsq_position
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
