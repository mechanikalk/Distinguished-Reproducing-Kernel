import BNLift
import BNThird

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
variable {J₀ : X → Prop}

/-- An abscissa answers yes if its distance passes the given test. -/
def BNSide (Q : X → X → Prop) (d : X) (J : X → Prop) (x _ : X) : Prop :=
  ∀ r, IntrinsicSum Q x d r → J r

theorem bn_cross (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (Wd : IntrinsicSum Q W d o) (anchor : BJPoint Q e o c W o)
    (pt : BJPoint Q e o c x U) (other : BJPoint Q e o c y V)
    (xr : IntrinsicSum Q x d r) (ys : IntrinsicSum Q y d s) (zt : IntrinsicSum Q z d t)
    (nW : ¬ SameRow Q W o) (third : BJThird Q e o d x U y V z)
    (law : BNLaw Q e o J₀) (yes : J₀ q) (jr : J₀ r) :
    ¬ SameRow Q s o ∧ J₀ s → J₀ t := by
  rintro ⟨ns,js⟩
  have rd := zr_neg w anchor.1 Wd
  have rr := zr_add w pt.1 rd xr
  have rs := zr_add w other.1 rd ys
  obtain ⟨k,st,_⟩ := am_total w (zr_axis w rs) t
  obtain ⟨⟨a,rk,sq⟩,anchorCase⟩ := bn_third w two en Wd anchor pt other xr ys zt nW third st
  apply (law.2 _ _ _ rs ns js st).mpr
  rcases ro_cases w r with zero|live
  · obtain ⟨h,ww,qh⟩ := anchorCase zero
    have prime := count_prime_three w two (an_swap w en)
    exact (law.2 _ _ _ (zr_whole w (.inl prime.1)) prime.2.1 yes qh).mp
      (law.1 h ⟨W,anchor.1,ww⟩)
  exact (law.2 _ _ _ rr live jr rk).mpr (law.1 _ sq)

theorem bn_closed (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (Wd : IntrinsicSum Q W d o) (anchor : BJPoint Q e o c W o)
    (nW : ¬ SameRow Q W o) (law : BNLaw Q e o J₀) (yes : J₀ q) :
    BHClosed Q e o d c (BNSide Q d J₀) := by
  intro x U y V z Z pt other _ third first second t zt
  have grp := an_group w
  obtain ⟨r,xr⟩ := grp.reversible.toProbeSum.total x d
  obtain ⟨s,ys⟩ := grp.reversible.toProbeSum.total y d
  have jr := first r xr
  have js := second s ys
  rcases ro_cases w s with so|ns
  · rcases ro_cases w r with ro|nr
    · have st := am_move w (show am_mul Q e o o t o from am_zero_left) (am_rev so) am_refl am_refl
      obtain ⟨h,ww,qh⟩ := (bn_third w two en Wd anchor pt other xr ys zt nW third st).2 ro
      exact (aq_live w qh (count_prime_three w two (an_swap w en)).2.1
        (aq_live w ww nW nW) am_refl).elim
    have ne := fun eq => nr (am_trans (grp.single ((ag_rows w eq am_refl am_refl).mp xr) ys) so)
    obtain ⟨m,l,u,xy,lz,mm,branch⟩ := third
    obtain ⟨_,b,left,right⟩ := branch.resolve_right (fun hit => ne hit.1)
    have swap : BJThird Q e o d y V x U z :=
      ⟨m,l,u,an_swap w xy,lz,mm,.inl ⟨fun yx => ne (am_rev yx),b,right,left⟩⟩
    exact bn_cross w two en Wd anchor other pt ys xr zt nW swap law yes js ⟨nr,jr⟩
  exact bn_cross w two en Wd anchor pt other xr ys zt nW third law yes jr ⟨ns,js⟩

#print axioms BNSide
#print axioms bn_cross
#print axioms bn_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
