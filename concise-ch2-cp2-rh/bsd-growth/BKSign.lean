import BKForce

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- A witnessed strictly negative double total at a positive index. -/
def BKDown (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (n : X) : Prop :=
  ∃ i v p, rc_count Q e o i ∧ ¬ SameRow Q i o ∧ Within Q e o i n ∧
    BOTotal Q e o F i v ∧ rc_count Q e o p ∧ ¬ SameRow Q p o ∧ IntrinsicSum Q v p o

theorem bk_disjoint (w : rw_marked Q e o f M D P)
    (up : BKUp Q e o F n) (neg : BKDown Q e o F n) : False := by
  obtain ⟨i,v,p,hi,_,le,atI,hp,np,vp⟩ := neg
  exact np (ro_proper w (roc_nonnegative w (up i v hi le atI)) (roc_nonnegative w hp) vp).2

/-- A finite search returns a witness, without a choice principle. -/
theorem bk_search (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hn : rc_count Q e o n) :
    BKUp Q e o F n ∨ BKDown Q e o F n := by
  have ds := bo_sum_data w (bo_sum_data w data)
  refine rc_induct hn (fun x => BKUp Q e o F x ∨ BKDown Q e o F x) ?_ ?_
  · intro x xo
    refine .inl ?_
    rintro i u hi ⟨a,ha,ia⟩ atI
    have io := (ro_proper w (roc_nonnegative w hi) (roc_nonnegative w ha)
      ((ag_rows w am_refl am_refl xo).mp ia)).1
    exact rc_null (bk_empty w io atI)
  intro a b ha prev ab
  rcases prev with up|⟨i,u,p,hi,ni,le,atI,hp,np,up⟩
  · have hb := rc_succ ha ab
    have nb := roc_live w ha ab
    obtain ⟨v,atB⟩ := ds.1 b hb nb
    have yes : rc_count Q e o v → BKUp Q e o F b := by
      intro hv i x hi le atI
      rcases hs_row_cases w i b with ib|no
      · exact count_move w hv (ds.2.2 b i v x hb nb (am_rev ib) atB atI)
      exact up i x hi (bqh_back w ab le no) atI
    rcases ds.2.1 b v hb nb atB with hv|⟨p,hp,pv⟩
    · exact .inl (yes hv)
    rcases hs_row_cases w p o with po|np
    · exact .inl (yes (rc_null ((rc_add_zero w po).mp (an_swap w pv))))
    exact .inr ⟨b,v,p,hb,nb,bo_inside w,atB,hp,np,an_swap w pv⟩
  exact .inr ⟨i,u,p,hi,ni,within_trans w le ⟨e,count_one w,ab⟩,atI,hp,np,up⟩

theorem bk_positive (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hn : rc_count Q e o n) (up : BKUp Q e o F n)
    (partialSum : BOScan Q e o (BKAt Q e o F n) o d v) : rc_count Q e o v := by
  refine partialSum (fun _ b => rc_count Q e o b) (fun _ _ _ bo => rc_null bo) ?_
  rintro a b i j ha ih ab (⟨_,t,atB,it⟩|⟨_,ij⟩)
  · exact count_add w ih (bk_up w data (rc_succ ha ab) (roc_live w ha ab) hn up atB) it
  exact count_move w ih ij

/-- No new negative total can arise before an earlier negative total. -/
theorem bk_pass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (up : BKUp Q e o F n) :
    BKUp Q e o (BODiv Q e o F) n := by
  intro i v hi le total
  obtain ⟨b,scan⟩ := bo_exists w (bk_at_data w data hi) (rc_null am_refl) hi
  have stop : BKUp Q e o F i := fun j x hj ji => up j x hj (within_trans w ji le)
  exact count_move w (bk_positive w data hi stop scan) (am_rev (bk_transfer w data hi total scan))

theorem bk_earlier (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (path : BORepeat Q e o F j G)
    (neg : BKDown Q e o G n) : BKDown Q e o F n := by
  obtain ⟨_,_,_,hi,_,⟨a,ha,ia⟩,_⟩ := id neg
  refine (bk_search w data (count_add w hi ha ia)).resolve_left ?_
  intro up
  have keep : BOData Q e o G ∧ BKUp Q e o G n := by
    refine path (fun _ H => BOData Q e o H ∧ BKUp Q e o H n) (fun _ _ => ⟨data,up⟩) ?_
    exact fun _ _ _ h _ => ⟨bo_repeat_data w h.1,bk_pass w h.1 h.2⟩
  exact bk_disjoint w keep.2 neg

#print axioms BKDown
#print axioms bk_disjoint
#print axioms bk_search
#print axioms bk_positive
#print axioms bk_pass
#print axioms bk_earlier
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
