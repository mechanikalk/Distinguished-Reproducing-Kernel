import BGeFresh
import BGeUnit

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

/-- After j=i+1 passes the part coming from the powers of one
    retained prime has rate p^j / (N (p-1)^i). -/
theorem bge_single (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e p)
    (pv : rpow_at Q e o p j v) (dy : rpow_at Q e o d i y)
    (hN : rc_count Q e o N) (cnt : BUCount Q e o A B p N)
    (Ny : am_mul Q e o N y u) : BGeRead Q e o (BFsInside Q e o p) G v u := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have he := count_one w
  have pe := am_one_right w (cd_axis w hp.1)
  have miss : ¬ CountDvd Q e o p e := by
    rintro ⟨b,hb,pb⟩
    exact hp.2.2.1 (factor_one w hp.1 hb pb).1
  have start := bge_unit w data (bk_unit w (bu_start am_refl am_refl) path) he am_refl
  obtain ⟨x,z,r,s,px,dz,ex,ez,_,keep⟩ :=
    bge_fresh w hA hB mask path hp he pe miss hd de he he start
  have rx := am_congr w ex am_one_left am_refl am_refl
  have sy := am_trans (am_congr w ez am_one_left am_refl am_refl) (rpow_unique w dz dy)
  obtain ⟨m,_,xp⟩ := cd_mul w (bmo_count w hp.1 px) hp.1
  have mv := rpow_unique w (rpow_succ px ij (aq_comm w xp (cd_axis w hp.1))) pv
  exact keep ph N v u hN cnt (am_move w xp (am_rev rx) am_refl mv)
    (am_move w Ny am_refl (am_rev sy) am_refl)

/-- The converse uses only the same observed double totals. The
    proposed denominator factor N must be the projective count. -/
theorem bge_exact (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e p)
    (pv : rpow_at Q e o p j v) (dy : rpow_at Q e o d i y)
    (hN : rc_count Q e o N) (Ny : am_mul Q e o N y u) :
    BGeRead Q e o (BFsInside Q e o p) G v u ↔ BUCount Q e o A B p N := by
  refine ⟨?_,fun cnt => bge_single w hA hB mask path ij hp ph hd de pv dy hN cnt Ny⟩
  intro rate
  obtain ⟨c,cnt,hc,_⟩ := bu_count w hA hB hp
  have hy := bmo_count w hd dy
  have nd := fun eq => hp.2.2.1 (am_rev ((rc_add_zero w eq).mp (an_swap w de)))
  have hv := bmo_count w hp.1 pv
  obtain ⟨b,hb,cy⟩ := cd_mul w hc hy
  have actual := bge_single w hA hB mask path ij hp ph hd de pv dy hc cnt cy
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have out := bo_repeat_data w (bfs_keep w data (bfs_inside w hp.1))
  have hu := count_mul w hN hy Ny
  obtain ⟨l,_,vu⟩ := cd_mul w hv hu
  obtain ⟨r,_,vb⟩ := cd_mul w hv hb
  have lr := bge_rigid w hv hb hv hu out actual rate vu (aq_comm w vb (cd_axis w hb))
  have ub := (am_cancel w (bmo_live w hp.2.1 pv) vu vb).mpr lr
  have Nc := (am_cancel w (bmo_live w nd dy)
    (aq_comm w Ny (cd_axis w hy)) (aq_comm w cy (cd_axis w hy))).mpr ub
  obtain ⟨m,a,k,pp,read,ae⟩ := cnt
  exact ⟨m,a,k,pp,read,(ag_rows w am_refl am_refl (am_rev Nc)).mp ae⟩

#print axioms bge_single
#print axioms bge_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
