import BCuSecantTest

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
variable {g h A B C U V R S T W : X}

/-- Three actual points on one line, with the sum of the abscissas
    fixed by the slope, including repetitions. -/
def BCuChord (Q : X → X → Prop) (e o A B x y u v z t m d : X) : Prop :=
  BUPoint Q e o A B x y ∧ BUPoint Q e o A B u v ∧ BUPoint Q e o A B z t ∧
  ZRational Q e o m ∧ ZRational Q e o d ∧ BPLineAt Q e o o m d x y ∧
  BPLineAt Q e o o m d u v ∧ BPLineAt Q e o o m d z t ∧
  ∃ l r, IntrinsicSum Q x u l ∧ IntrinsicSum Q l z r ∧ am_mul Q e o m m r

theorem bcu_secant (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B x y) (other : BUPoint Q e o A B u v)
    (ne : ¬ SameRow Q x u) : ∃ z t m d, BCuChord Q e o A B x y u v z t m d := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero : ZRational Q e o o := zr_whole w (.inl (rc_null am_refl))
  obtain ⟨m,d,rm,rd,lx,lu,_⟩ := bp_slope w zero pt.1 pt.2.1 other.1 other.2.1 ne
  obtain ⟨l,xu⟩ := plus x u
  obtain ⟨r,mm,_⟩ := am_total w (zr_axis w rm) m
  obtain ⟨z,sum⟩ := grp.reversible.onto l r
  have rz := zr_sub w (zr_mul w rm rm mm) (zr_add w pt.1 other.1 xu) sum
  obtain ⟨a,mz,_⟩ := am_total w (zr_axis w rm) z
  obtain ⟨t,ad⟩ := plus a d
  have rt := zr_add w (zr_mul w rm rz mz) rd ad
  have lz : BPLineAt Q e o o m d z t :=
    ⟨z,a,(rc_add_zero w am_refl).mpr am_refl,mz,ad⟩
  obtain ⟨k,form⟩ := bcu_quot w (zr_axis w pt.1) (zr_axis w rz) A
  obtain ⟨s,yt⟩ := plus y t
  have ms := bcu_quot_switch w hA hB pt other ne lx lu lz rz xu sum mm form yt
  have last := (bcu_quot_test w hA hB pt rz rt lx lz form yt).2 ms
  exact ⟨z,t,m,d,pt,other,last,rm,rd,lx,lu,lz,l,r,xu,sum,mm⟩

/-- If the third abscissa repeats the first one, the same secant
    comparison at u = x reads m(2y) = 3x² + A. -/
theorem bcu_contact (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (chord : BCuChord Q e o A B x y u v z t m d)
    (ne : ¬ SameRow Q x u) (xz : SameRow Q x z)
    (xx : am_mul Q e o x x a) (xx2 : IntrinsicSum Q a a b)
    (xx3 : IntrinsicSum Q b a c) (yy : IntrinsicSum Q y y r)
    (my : am_mul Q e o m r s) : IntrinsicSum Q c A s := by
  obtain ⟨pt,other,_,_,_,lx,lu,_,l,q,xu,lz,mm⟩ := chord
  have grp := an_group w
  obtain ⟨i,add⟩ := grp.reversible.toProbeSum.total x x
  obtain ⟨_,xi,_⟩ := am_total w (ad_axis w xx) i
  have xb := am_move w xi am_refl am_refl (grp.single (ag_distrib w add xx xx xi) xx2)
  obtain ⟨k,cA⟩ := grp.reversible.toProbeSum.total c A
  have form : BCuQuot Q e o A x x k := ⟨a,i,b,c,xx,add,xb,xx3,cA⟩
  have sum := (ag_rows w am_refl (am_rev xz) am_refl).mp lz
  have mk := bcu_quot_switch w hA hB pt other ne lx lu lx pt.1 xu sum mm form yy
  exact (ag_rows w am_refl am_refl (am_congr w mk my am_refl am_refl)).mp cA

#print axioms BCuChord
#print axioms bcu_secant
#print axioms bcu_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
