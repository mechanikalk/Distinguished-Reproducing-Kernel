import BSzLast
import BSzWeight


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

/-- Subtract just the stopped multiplicity. Use the same subtraction
    for either the proper differences or the full divisor totals. -/
def BSzRest (Q : X → X → Prop) (e o : X) (W G : X → X → Prop) (n v : X) : Prop :=
  ∃ x y, BSzKeep Q e o W W n x ∧ G n y ∧ IntrinsicSum Q x v y

theorem bsz_rest (w : rw_marked Q e o f M D P) (data : BOData Q e o W)
    (out : BOData Q e o G) : BOData Q e o (BSzRest Q e o W G) := by
  have src := bsz_keep w data data
  have grp := an_group w
  refine ⟨?_,?_,?_⟩
  · intro n hn nn
    obtain ⟨x,nx⟩ := src.1 n hn nn
    obtain ⟨y,ny⟩ := out.1 n hn nn
    obtain ⟨v,xv⟩ := grp.reversible.onto x y
    exact ⟨v,x,y,nx,ny,xv⟩
  · rintro n v hn nn ⟨x,y,nx,ny,xv⟩
    obtain ⟨r,xr⟩ := grp.reversible.onto x o
    exact whole_add w (whole_neg w (src.2.1 n x hn nn nx) xr) (out.2.1 n y hn nn ny)
      (az_rotate w (an_swap w xr) xv (grp.reversible.toProbeSum.zero (ra_origin w) v).1)
  rintro n m u v hn nn nm ⟨x,y,nx,ny,xu⟩ ⟨r,s,mr,ms,rv⟩
  exact grp.cancel ((ag_rows w (src.2.2 n m x r hn nn nm nx mr) am_refl
    (out.2.2 n m y s hn nn nm ny ms)).mp xu) rv am_refl

theorem bsz_add (w : rw_marked Q e o f M D P) (data : BOData Q e o W)
    (out : BOData Q e o G) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (nx : BSzKeep Q e o W W n x) (nv : BSzRest Q e o W G n v) (ny : G n y) :
    IntrinsicSum Q x v y := by
  obtain ⟨a,b,na,nb,av⟩ := nv
  exact (ag_rows w ((bsz_keep w data data).2.2 n n a x hn nn am_refl na nx)
    am_refl (out.2.2 n n b y hn nn am_refl nb ny)).mp av

/-- At every endpoint, including those before the first contribution,
    the removed double total and the remaining double total add back. -/
theorem bsz_totals (w : rw_marked Q e o f M D P) (data : BOData Q e o W)
    (out : BOData Q e o G)
    (nx : BOTotal Q e o (BSzKeep Q e o W W) n x)
    (nv : BOTotal Q e o (BSzRest Q e o W G) n v) (ny : BOTotal Q e o G n y) :
    IntrinsicSum Q x v y := by
  have rest := bsz_rest w data out
  exact bk_sum (F:=BOScan Q e o (BSzKeep Q e o W W) o) w (bo_sum_data w rest)
    (bo_sum_data w out) (fun _ _ _ _ _ _ => bk_sum (F:=BSzKeep Q e o W W) w rest out
      (fun _ _ _ _ => bsz_add w data out)) nx nv ny

theorem bsz_thin (w : rw_marked Q e o f M D P)
    (path : BInStack Q e o (BAOnes Q e) s W) (out : BOData Q e o G) :
    BOThin Q e o (BSzRest Q e o W G) ↔ BOThin Q e o G := by
  have data := (bin_layer w (ba_ones w) path).2
  exact bin_thin w (bsz_keep w data data) (bsz_rest w data out) out
    (fun _ _ _ _ => bsz_add w data out) (bsz_small w path).2

/-- At the original divisor depth no assumption about earlier
    orders is needed. -/
theorem bsz_fades (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (path : BInStack Q e o (BAOnes Q e) s W) (full : BORepeat Q e o F s H) :
    BOThin Q e o (BSzRest Q e o W H) ↔ BOFades Q e o F s :=
  (bsz_thin w path (bo_layer w src full).2).trans
    (bo_replace w src src (fun n _ _ hn nn => src.2.2 n n _ _ hn nn am_refl) full am_refl).symm

#print axioms BSzRest
#print axioms bsz_rest
#print axioms bsz_add
#print axioms bsz_totals
#print axioms bsz_thin
#print axioms bsz_fades
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
