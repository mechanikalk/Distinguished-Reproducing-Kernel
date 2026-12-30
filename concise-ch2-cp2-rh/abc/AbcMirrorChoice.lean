import AbcMirrorCompare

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

variable {K C Y U W : X}

/-- One original failing decomposition and its own image. The
    representative of the original height may vary. -/
def AbcMirrorChoice (Q : X → X → Prop) (e o k c K : X) : Prop :=
  ∃ a b d n r s, SameRow Q c d ∧ AbcPoint Q e o a b d n r ∧
    (¬ AbcEstimate Q e o d r k e) ∧ AbcMirrorImage Q e o a b d r K s

theorem abc_mirror_move (eq : SameRow Q c d)
    (hit : AbcMirrorChoice Q e o k c K) : AbcMirrorChoice Q e o k d K := by
  obtain ⟨a,b,u,n,r,s,cu,rest⟩ := hit
  exact ⟨a,b,u,n,r,s,am_trans (am_rev eq) cu,rest⟩

/-- At the translated exponent the same radical and lift witness
    the failure, including for an original ratio arbitrarily near one. -/
theorem abc_mirror_pick (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (index : AbcMirrorIndex Q e k p)
    (choice : AbcMirrorChoice Q e o k c K) : AbcTriPick Q e o p K := by
  obtain ⟨_,_,_,_,_,_,_,point,miss,image⟩ := choice
  refine (abc_tri_choice w image.1 hp (count_one w) (am_one_live w)).resolve_left ?_
  exact fun bound => miss (abc_mirror_descent w point image index
    (count_one w) (am_one_live w) am_one_left am_one_left bound)

theorem abc_mirror_choice (w : rw_marked Q e o f M D P)
    (pick : AbcEarlyHeight Q e o k c) : ∃ K, AbcMirrorChoice Q e o k c K := by
  obtain ⟨a,b,n,r,l,x,y,point,kl,ck,rl,yx⟩ := (abc_common_height w).mp pick
  obtain ⟨K,s,image⟩ := abc_mirror_construct w point (abc_smooth_reach w point kl ck rl yx)
  exact ⟨K,a,b,c,n,r,s,am_refl,point,
    fun bound => read_no_back w yx (bound x y y ⟨ck,⟨l,kl,rl⟩,am_one_left⟩),image⟩

/-- Both estimates are read at the very same square root z. -/
theorem abc_mirror_size (w : rw_marked Q e o f M D P)
    (choice : AbcMirrorChoice Q e o k c K) :
    rc_count Q e o K ∧ (¬ SameRow Q K o) ∧ TurnRoot Q e o K ∧
    ∃ z C T F, rc_count Q e o z ∧ Smaller Q e o e z ∧ am_mul Q e o z z K ∧
      am_mul Q e o c c C ∧ Within Q e o z C ∧
      IntrinsicSum Q z z T ∧ IntrinsicSum Q T T F ∧ Within Q e o C F := by
  obtain ⟨_,_,_,_,_,_,cd,_,_,tri,z,_,u,_,_,C,T,F,hz,_,_,uz,zz,_,_,_,dd,zC,zT,TF,CF,
    _,_,_,_,out,legs,_⟩ := choice
  obtain ⟨hK,nK,_,_,root⟩ := abc_tri_data w tri
  have nu : ¬ SameRow Q u o := fun uo => out.2.2.1 ((am_zero w legs.2.2.2.1).mpr (.inl uo))
  have eu := divisor_within w (count_one w) nu ⟨u,legs.1,am_one_left⟩
  exact ⟨hK,nK,root,z,C,T,F,hz,abc_smooth_above w (count_one w) hz eu uz,zz,
    am_move w dd (am_rev cd) (am_rev cd) am_refl,zC,zT,TF,CF⟩

theorem abc_mirror_ceiling (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (hY : rc_count Q e o Y)
    (cY : Within Q e o c Y) (YY : am_mul Q e o Y Y U) (UU : am_mul Q e o U U W)
    (choice : AbcMirrorChoice Q e o k c K) : Within Q e o K W := by
  obtain ⟨_,_,_,_,_,_,_,hz,_,zz,cc,zC,_⟩ := abc_mirror_size w choice
  have zU := within_trans w zC (abc_mul_mono w hc hY cY cY cc YY)
  exact abc_mul_mono w hz (count_mul w hY hY YY) zU zU zz UU

#print axioms AbcMirrorChoice
#print axioms abc_mirror_move
#print axioms abc_mirror_pick
#print axioms abc_mirror_choice
#print axioms abc_mirror_size
#print axioms abc_mirror_ceiling
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
