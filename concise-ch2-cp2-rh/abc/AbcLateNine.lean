import AbcLateForce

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
variable {A B C E F H I J K L R S T U V W Y Z : X}

/-- No nontrivial prime in the class is visible through V. -/
theorem abc_late_start (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hh : rc_count Q e o h)
    (hV : rc_count Q e o V) (nV : ¬ SameRow Q V o) (dV : Within Q e o d V)
    (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o) (YV : Within Q e o Y V)
    (row : AbcLateRow Q e o d h V Y z) : SameRow Q z e := by
  rcases hs_row_cases w z e with ze|ne
  · exact ze
  have good := (abc_late_exact w two hh hV nV dV hY nY row row.1 row.2.1).mp (cd_self w row.1)
  obtain ⟨p,hp,pz⟩ := count_prime_factor w row.1 row.2.1 ne
  have pY := abc_layer_peak w two hh hY nY row.1 row.2.1 good.2 hp
    (rpow_one w (cd_axis w hp.1)) pz
  exact (read_no_back w (abc_ray_above w hV hp (good.1 p hp pz)) (within_trans w pY YV)).elim

/-- The selected height nine forces a later finite row with
    more than E distinct prime factors and size above Y^E. -/
def AbcLateNine (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ E, rc_count Q e o E →
    ∃ d K, IntrinsicSum Q e e d ∧ rc_count Q e o K ∧ (¬ SameRow Q K o) ∧
      ∀ V h, rc_count Q e o h → AbcRayScale Q e o d K V h →
        ∃ Y z H r t u x, rc_count Q e o Y ∧ AbcLateRow Q e o d h V Y z ∧
          rpow_at Q e o Y E H ∧ Smaller Q e o H z ∧ AbcRadical Q e o z r ∧
          CountLength Q e o r t ∧ Smaller Q e o E t ∧ rpow_at Q e o Y t u ∧
          Within Q e o z u ∧ am_mul Q e o t V x ∧ Smaller Q e o x Y

theorem abc_late_nine (w : rw_marked Q e o f M D P) : AbcLateNine Q e o := by
  intro E hE
  obtain ⟨d,_,g,k,c,two,_,four,five,_,nine⟩ := abc_column_seed w
  have hd := rc_succ (count_one w) two
  have hg := count_mul w hd hd four
  obtain ⟨_,_,_,_,_,_,_,_,force⟩ := abc_late_force w d E two hE
  obtain ⟨_,K,_,_,hK,nK,send⟩ := force k (rc_succ hg five) (roc_live w hg five)
  refine ⟨d,K,two,hK,nK,?_⟩
  intro V h hh scale
  obtain ⟨Y,z,H,hY,cY,row,YH,Hz⟩ := send V h hh scale c nine
  obtain ⟨hV,nV,dV⟩ := abc_late_scale w two scale
  obtain ⟨_,_,_,_,_,_,_,point,_⟩ := (abc_common_height w).mp nine
  have eY := (abc_order w hY (count_one w)).resolve_left (fun Ye =>
    read_no_back w (abc_first_above w point) (within_trans w cY Ye))
  have nY : ¬ SameRow Q Y o := fun yo => read_no_back w eY
    ⟨e,count_one w,an_swap w ((rc_add_zero w yo).mpr am_refl)⟩
  have good := (abc_late_exact w two hh hV nV dV hY nY row row.1 row.2.1).mp (cd_self w row.1)
  obtain ⟨_,r,t,u,x,rad,len,Yt,tV,zu,xY⟩ := abc_layer_size w d h V Y z two hh hV hY nY
    row.1 row.2.1 good.2 good.1
  have Et := (abc_order w (tally_output w (length_weight w) len) hE).resolve_left (fun tE =>
    read_no_back w Hz (within_trans w zu ((abc_index_order w hY eY Yt YH).mp tE)))
  exact ⟨Y,z,H,r,t,u,x,hY,row,YH,Hz,rad,len,Et,Yt,zu,tV,xY⟩

#print axioms abc_late_start
#print axioms AbcLateNine
#print axioms abc_late_nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
