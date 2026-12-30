import BZeRoom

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

/-- A bound on every first sum applies at the quotient endpoint
    as well. The same power of n covers that smaller endpoint. -/
theorem bze_forward_part (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (hc : rc_count Q e o c) (hd : rc_count Q e o d) (ed : Smaller Q e o e d)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (band : BZcBand Q e o j s c F)
    (read : BOScan Q e o (BKStride Q e o F d) o n x) : BZcSize Q e o j s c n x := by
  obtain ⟨q,_,hq,⟨l,hl,_,ql⟩,_,_,part⟩ := bcr_quot w data hn nn hd ed read
  have size : BZcSize Q e o j s c q x := by
    rcases hs_row_cases w q o with qo|nq
    · exact bzc_empty w hs sj hc hq qo part
    exact band q x hq nq part
  obtain ⟨a,b,v,z,ha,box,ab,qv,cv,bz⟩ := size
  obtain ⟨y,ny,hy⟩ := bmo_pow w hn hs
  obtain ⟨t,_,cy⟩ := cd_mul w hc hy
  exact ⟨a,b,y,t,ha,box,ab,ny,cy,within_trans w bz
    (be_mono w hc (bmo_mono w hq hn ⟨l,hl,ql⟩ qv ny) cv cy)⟩

/-- Applying the opposite filter costs at most 1+p+p copies of the
    same bound. The sign of the coefficient need not be known. -/
theorem bze_forward (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (pp : am_mul Q e o p p q)
    (pe : IntrinsicSum Q p e l) (lp : IntrinsicSum Q l p u)
    (box : Box Q e o a p) (rel : BEFilter Q e o p a F G)
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (uj : rpow_at Q e o u j v) (hc : rc_count Q e o c)
    (vc : am_mul Q e o v c b) (band : BZcBand Q e o j s c F) :
    BZcBand Q e o j s b G := by
  have hu := count_add w (rc_succ hp.1 pe) hp.1 lp
  have hq := count_mul w hp.1 hp.1 pp
  have step := bk_stride w data hp.1 hp.2.1
  intro n x hn nn obs
  obtain ⟨y,read⟩ := (bo_sum_data w data).1 n hn nn
  obtain ⟨z,m,k,stride,twice,old,L',R',S',pm,az,yl,kr⟩ :=
    be_scan w step (bk_stride w step hp.1 hp.2.1) out (cd_axis w hp.1) (bx_box_axis w box) rel read
  have square : BOScan Q e o (BKStride Q e o F q) o n m :=
    bsx_scan (F:=BKStride Q e o (BKStride Q e o F p) p)
      (fun _ _ hit => be_square_pair w hp.1 hp.2.1 pp (fun _ _ v => v) hit) twice
  have first := bze_forward_part w data hs sj hc hp.1 (bzc_above w hp (bo_inside w))
    hn nn band stride
  have second := bze_forward_part w data hs sj hc hq
    (bzc_above w hp (count_square_bound w hp.1 pp)) hn nn band square
  obtain ⟨h,i,t,r,hh,kh,hi,nt,bt,ir⟩ := bze_room w hp.1 hp.1 pe lp
    (bzc_room w hu uj hc vc hn (band n y hn nn read))
    (bzc_room w hu uj hc vc hn second)
    (bzc_room w hu uj hc vc hn first)
    (be_self w hp.1) box pm az yl kr
  have kx := (bo_sum_data w out).2.2 n n k x hn nn am_refl old obs
  exact ⟨h,i,t,r,hh,bo_box w kx kh,hi,nt,bt,ir⟩

#print axioms bze_forward_part
#print axioms bze_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
