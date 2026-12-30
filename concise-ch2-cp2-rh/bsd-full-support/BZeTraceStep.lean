import BZeSafe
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

/-- Invert the filter at q=p². The first delay is counted d times
    and the second, already multiplied by q, once. The observed row
    contributes the last copy, leaving d+2=q−1 in total. -/
theorem bze_trace_step (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o H)
    (hp : CountPrime Q e o p) (pp : am_mul Q e o p p q)
    (qq : am_mul Q e o q q t) (qt : am_mul Q e o q t r)
    (large : Within Q e o r j)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e l)
    (le : IntrinsicSum Q l e u) (ue : IntrinsicSum Q u e q)
    (box : Box Q e o a d) (rel : BEFilter Q e o q a F H)
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (uj : rpow_at Q e o u j v) (hc : rc_count Q e o c)
    (vc : am_mul Q e o v c b) (band : BZcBand Q e o j s c H) :
    BZcBand Q e o j s b F := by
  have hu := rc_succ (rc_succ hd de) le
  have hb := count_mul w (bmo_count w hu uj) hc vc
  have hq := count_mul w hp.1 hp.1 pp
  have nq := aq_live w pp hp.2.1 hp.2.1
  have ht := count_mul w hq hq qq
  have pq := count_square_bound w hp.1 pp
  have pt := within_trans w pq (count_square_bound w hq qq)
  obtain ⟨first,second⟩ := bze_trace_safe w hq nq hu ue hs sj qq qt large
  have step := bk_stride w data hq nq
  intro n x hn nn obs
  refine row_count_descent w (fun i => ∀ y, ¬ SameRow Q i o → BOScan Q e o F o i y →
    BZcSize Q e o j s b i y) ?_ hn x nn obs
  intro i hi earlier y ni read
  obtain ⟨z,m,k,stride,twice,old,L',R',S',qm,az,yl,kr⟩ :=
    be_scan w step (bk_stride w step hq nq) out (cd_axis w hq) (bx_box_axis w box) rel read
  have square : BOScan Q e o (BKStride Q e o F t) o i m :=
    bsx_scan (F:=BKStride Q e o (BKStride Q e o F q) q)
      (fun _ _ hit => be_square_pair w hq nq qq (fun _ _ v => v) hit) twice
  have one := be_self w (count_one w)
  exact bze_room w hd (count_one w) de le
    (bzc_room w hu uj hc vc hi (band i k hi ni old))
    (bzc_stride w data hs sj hu hb hq (bzc_above w hp pq) (count_one w)
      first hi ni earlier stride one am_one_left)
    (bzc_stride w data hs sj hu hb ht (bzc_above w hp pt) hq
      second hi ni earlier square (be_self w hq) qm)
    box one az am_one_left kr yl

#print axioms bze_trace_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
