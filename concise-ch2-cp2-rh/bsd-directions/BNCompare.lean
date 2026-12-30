import BNFamily
import BNWitness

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}


/-- Use the same graph, shifts and reference. The trace and
    repeated area lose a distinction retained by the two scans. -/
def BNCompare (Q : X → X → Prop) (e o i p n q j k l : X) : Prop :=
  ∃ m g b h d c W x U y V r s a, IntrinsicSum Q m e l ∧ IntrinsicSum Q l e g ∧
    am_mul Q e o m l b ∧ IntrinsicSum Q b e h ∧ am_mul Q e o g h d ∧
    rc_count Q e o d ∧ ¬ SameRow Q d o ∧ hs_cube Q e o d c ∧ IntrinsicSum Q W d o ∧
    am_mul Q e o l g a ∧ IntrinsicSum Q a x o ∧ am_mul Q e o l d y ∧
    IntrinsicSum Q x d r ∧ IntrinsicSum Q y d s ∧ ¬ SameRow Q r o ∧ ¬ SameRow Q s o ∧
    ¬ BNBase Q e o q r ∧ ¬ BNBase Q e o q s ∧
    (∃ t, am_mul Q e o r s t ∧ ¬ BNBase Q e o q t) ∧ BNSeparate Q e o d c W x U y V ∧
    ∃ u E H, am_mul Q e o u n d ∧ BNFamily Q e o i p n q k d c W u ∧
      hs_cube Q e o n E ∧ IntrinsicSum Q H n o ∧ BHOne Q e o n j E H ∧
      BNPoints Q e o q d c ∧ ¬ BNPoints Q e o q n E ∧
      (∀ x U, ¬ BHOne Q e o x U c W) ∧
      (∃ C, HVSequence Q e o i p C) ∧
      ∀ C, HVSequence Q e o i p C →
        (∃ z, IntrinsicSum Q q z o ∧ BSDOrderOne Q o C z ∧ BIOrderTwo Q e o C z) ∧
        ∀ z a b, Aligned Q e z → Aligned Q e a → ¬ SameRow Q a o →
          Aligned Q e b → ¬ SameRow Q b o →
          ¬ BNAreas Q e o n q k e C z a b ∧
          (BNAreas Q e o n q k u C z a b ↔ BSDOrderOne Q o C z) ∧
          (BNAreas Q e o n q k u C z a b ↔ BIOrderTwo Q e o C z)

theorem bn_compare (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k) (qq : IntrinsicSum Q q q l)
    (prime : CountPrime Q e o n) (old : hs_cube Q e o n E)
    (Hn : IntrinsicSum Q H n o) (gen : BHOne Q e o n j E H)
    (existsC : ∃ C, HVSequence Q e o i p C)
    (orders : ∀ C, HVSequence Q e o i p C →
      ∃ s, IntrinsicSum Q q s o ∧ BSDOrderOne Q o C s) :
    BNCompare Q e o i p n q j k l := by
  obtain ⟨m,g,b,h,d,c,W,x,U,y,V,r,s,a,me,le,ml,be,gh,hd,nd,cube,Wd,lg,ax,ly,
    xr,ys,nr,ns,first,second,both,split⟩ := bn_witness w two en nn qq
  obtain ⟨u,nu⟩ := by_div w (cd_axis w prime.1) prime.2.1 d
  have hu := bp_div w (zr_whole w (.inl prime.1)) (zr_whole w (.inl hd)) prime.2.1 nu
  have un := aq_comm w nu (zr_axis w hu)
  have small := bn_family w kc lc hi hp pn two en nn qj qq prime prime.1 prime.2.1 old Hn am_one_left
  have large := bn_family w kc lc hi hp pn two en nn qj qq prime hd nd cube Wd un
  have yes : BNPoints Q e o q d c :=
    ⟨x,U,y,V,r,s,split.2.1,split.2.2.1,xr,ys,nr,ns,first,second,both⟩
  have no := small.2.2.2.1 n j gen
  refine ⟨m,g,b,h,d,c,W,x,U,y,V,r,s,a,me,le,ml,be,gh,hd,nd,cube,Wd,lg,ax,ly,xr,ys,
    nr,ns,first,second,both,split,u,E,H,un,large,old,Hn,gen,yes,no,
    fun x U single => large.2.2.2.1 x U single yes,existsC,?_⟩
  intro C seq
  have law := bi_law w hi kc lc seq
  obtain ⟨z,qz,order⟩ := orders C seq
  have rz := az_diff_axis w (an_sum_axis w am_unit (cd_axis w prime.1) en) (am_null w) qz
  refine ⟨⟨z,qz,order,(law z rz).1.mp order⟩,?_⟩
  intro t A B rt ra na rb nb
  have left := small.2.2.2.2 C seq t A B rt ra na rb nb
  have right := large.2.2.2.2 C seq t A B rt ra na rb nb
  have test : BNAreas Q e o n q k u C t A B ↔ BSDOrderOne Q o C t :=
    ⟨fun fit => (right.mp fit).1,fun good => right.mpr ⟨good,yes⟩⟩
  exact ⟨fun fit => no (left.mp fit).2,test,test.trans (law t rt).1⟩

#print axioms BNCompare
#print axioms bn_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
