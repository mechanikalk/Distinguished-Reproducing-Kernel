import BRRun
import BRScan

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


/-- At the actual abscissa A with distance B from the anchor.
    The normalized rows x and r are fixed before varying the graph. -/
def BRMove (Q : X → X → Prop) (e o i p n k c u A B : X) : Prop :=
  ∃ x r, ZRational Q e o x ∧ am_mul Q e o u x A ∧ IntrinsicSum Q x n r ∧
    am_mul Q e o u r B ∧
    (∀ Y, BJPoint Q e o c A Y → ¬ SameRow Q Y o ∧
      (BROdd Q e o n A → BRRun Q e o A Y c)) ∧
    ∀ C, HVSequence Q e o i p C → ∀ s a b, Aligned Q e s →
      Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b → ¬ SameRow Q b o →
      (∀ m, BRScan Q e o n k u C s a b x r m ↔
        BSDOrderOne Q o C s ∧ ∃ Y, BJPoint Q e o c A Y ∧ am_mul Q e o m B Y) ∧
      ((∃ m, BRScan Q e o n k u C s a b x r m) ↔
        BSDOrderOne Q o C s ∧ ∃ Y, BJPoint Q e o c A Y)

theorem br_move (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k) (qq : IntrinsicSum Q q q l)
    (prime : CountPrime Q e o n) (hd : rc_count Q e o d)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (hA : ZRational Q e o A) (Ad : IntrinsicSum Q A d B) (nB : ¬ SameRow Q B o) :
    BRMove Q e o i p n k c u A B := by
  obtain ⟨x,r,rx,ux,xr,ur,_,coord⟩ := by_coord (c:=c) w hu nu un hA Ad
  have nr := fun ro => nB ((am_zero w ur).mpr (.inr ro))
  have rB := zr_add w hA (zr_whole w (.inl hd)) Ad
  have slope : ∀ Y, ZRational Q e o Y → ∃ m, am_mul Q e o m B Y := by
    intro Y hY
    obtain ⟨m,Bm⟩ := by_div w (zr_axis w rB) nB Y
    have ax := zr_axis w (bp_div w rB hY nB Bm)
    exact ⟨m,aq_comm w Bm ax⟩
  have live : ∀ Y m, BJPoint Q e o c A Y → am_mul Q e o m B Y → ¬ SameRow Q m o := by
    intro Y m pt mB
    have chord := (coord Y m).mpr ⟨pt,nB,mB⟩
    obtain ⟨_,_,_,_,_,_,_,_,mm,uv,_⟩ := by_turn w kc lc hi hp pn two en nn qj cube hu nu un chord
    obtain ⟨T,read,all⟩ := bp_read w kc lc hi hp pn two en rx
    have rv := by_slope w kc lc hi hp pn two en cube hu nu un chord mm uv read
    intro mo
    have vo := ((am_zero w uv).mp ((am_zero w mm).mpr (.inl mo))).resolve_left nu
    exact (all T read).2.2.2 ((am_zero w rv).mpr (.inr vo))
  refine ⟨x,r,rx,ux,xr,ur,?_,?_⟩
  · intro Y pt
    obtain ⟨m,mB⟩ := slope Y pt.2.1
    have ny := aq_live w mB (live Y m pt mB) nB
    exact ⟨ny,br_run w two prime en nn (bp_whole_cube w (.inl hd) cube) pt ny⟩
  intro C seq s a b rs ra na rb nb
  have law : ∀ m, BRScan Q e o n k u C s a b x r m ↔
      BSDOrderOne Q o C s ∧ ∃ Y, BJPoint Q e o c A Y ∧ am_mul Q e o m B Y := by
    intro m
    have read := br_scan (m:=m) w kc lc hi hp pn two en nn qj qq cube hu nu un rx xr nr seq rs ra na rb nb
    constructor
    · intro yes
      obtain ⟨order,_,Y,chord⟩ := read.mp yes
      obtain ⟨pt,_,mB⟩ := (coord Y m).mp chord
      exact ⟨order,Y,pt,mB⟩
    rintro ⟨order,Y,pt,mB⟩
    exact read.mpr ⟨order,live Y m pt mB,Y,(coord Y m).mpr ⟨pt,nB,mB⟩⟩
  refine ⟨law,⟨?_,?_⟩⟩
  · rintro ⟨m,yes⟩
    obtain ⟨order,Y,pt,_⟩ := (law m).mp yes
    exact ⟨order,Y,pt⟩
  rintro ⟨order,Y,pt⟩
  obtain ⟨m,mB⟩ := slope Y pt.2.1
  exact ⟨m,(law m).mpr ⟨order,Y,pt,mB⟩⟩

#print axioms BRMove
#print axioms br_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
