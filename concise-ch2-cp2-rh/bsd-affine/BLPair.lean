import BLFold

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

/-- At index n retain the products on m*d=n. -/
def BLPair (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (n m d v : X) : Prop :=
  ∃ a b, G m a ∧ BKDivCell Q e o F n d m b ∧ am_mul Q e o a b v

theorem bl_pairs (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (n : X) :
    (∀ m, rc_count Q e o m → ¬ SameRow Q m o → BOData Q e o (BLPair Q e o F G n m)) ∧
    (∀ d, rc_count Q e o d → ¬ SameRow Q d o → BOData Q e o (fun m v => BLPair Q e o F G n m d v)) := by
  have cells := bk_div_cells w data n
  refine ⟨?_,fun d hd nd => bl_fold_product w coeff (cells.1 d hd nd)⟩
  intro m hm nm
  have fixed : BOData Q e o (fun _ t => G m t) :=
    ⟨fun _ _ _ => coeff.1 m hm nm,fun _ t _ _ => coeff.2.1 m t hm nm,
      fun _ _ s t _ _ _ => coeff.2.2 m m s t hm nm am_refl⟩
  exact bl_fold_product w fixed (cells.2 m hm nm)

theorem bl_pair_same (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (l : BLPair Q e o F G n m d u) (r : BLPair Q e o G F n d m v) :
    SameRow Q u v := by
  obtain ⟨a,b,ma,x,ab⟩ := l
  obtain ⟨c,i,dc,y,ci⟩ := r
  rcases x with ⟨dm,db⟩|⟨no,bo⟩
  · obtain ⟨_,mi⟩ := y.resolve_right (fun miss => miss.1 (aq_comm w dm (cd_axis w hm)))
    exact am_congr w (aq_comm w ab (ad_axis w (am_move w ci
      (data.2.2 d d c b hd nd am_refl dc db) am_refl am_refl))) ci
      (data.2.2 d d b c hd nd am_refl db dc) (coeff.2.2 m m a i hm nm am_refl ma mi)
  obtain ⟨_,io⟩ := y.resolve_left (fun hit => no (aq_comm w hit.1 (cd_axis w hd)))
  exact am_trans ((am_zero w ab).mpr (.inr bo)) (am_rev ((am_zero w ci).mpr (.inr io)))

theorem bl_pair_row (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    BOAgree Q e o (fun m v => BOScan Q e o (BLPair Q e o F G n m) o n v)
      (fun m v => BLTerm Q e o F G m n v) := by
  rintro m v t hm nm scan ⟨a,b,ma,atB,ab⟩
  obtain ⟨i,line⟩ := bo_exists w ((bk_div_cells w data n).2 m hm nm) (rc_null am_refl) hn
  have ib := bk_div_column w data nn m i b hm nm line atB
  refine am_congr w (bl_fold_scale (F:=fun d t => BKDivCell Q e o F n d m t) w
    ((bl_pairs w data coeff n).1 m hm nm) (ad_axis w ab) ?_ line scan) ab am_refl ib
  rintro d x y hd nd left ⟨c,r,mc,right,cr⟩
  exact am_move w cr (coeff.2.2 m m c a hm nm am_refl mc ma)
    (((bk_div_cells w data n).2 m hm nm).2.2 d d r x hd nd am_refl right left) am_refl

#print axioms BLPair
#print axioms bl_pairs
#print axioms bl_pair_same
#print axioms bl_pair_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
