import BOChain

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n q a d c A J : X}

/-- A first choice exists exactly when an actual position escapes
    the anchor test on at least one of the two cubics. -/
theorem bo_one (w : rw_marked Q e o f M D P) :
    BOIndependent Q e o q a d c A J e ↔
      BOChoice Q e o d c A J (BNBase Q e o q) (BNBase Q e o a) := by
  constructor
  · rintro ⟨L,R,path⟩
    let fresh := BOChoice Q e o d c A J (BNBase Q e o q) (BNBase Q e o a)
    let start := fun i (F G : X → Prop) => SameRow Q i o ∧
      (∀ r, BNBase Q e o q r → F r) ∧ (∀ r, BNBase Q e o a r → G r)
    have test : start e L R ∨ fresh := by
      refine path (fun i F G => start i F G ∨ fresh) ?_ ?_ ?_
      · exact fun _ io => .inl ⟨io,fun _ h => h,fun _ h => h⟩
      · rintro i j F G r (⟨_,left,_⟩|yes) _ hit miss
        · exact .inr (.inl ⟨r,hit,fun h => miss (left r h)⟩)
        exact .inr yes
      rintro i j F G r (⟨_,_,right⟩|yes) _ hit miss
      · exact .inr (.inr ⟨r,hit,fun h => miss (right r h)⟩)
      exact .inr yes
    exact test.resolve_left (fun h => am_one_live w h.1)
  have start : BOChain Q e o q a d c A J o (BNBase Q e o q) (BNBase Q e o a) :=
    bo_chain_start am_refl
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  rintro (⟨r,hit,miss⟩|⟨r,hit,miss⟩)
  · exact ⟨_,_,bo_left start step hit miss⟩
  exact ⟨_,_,bo_right start step hit miss⟩

/-- The product exclusion is exactly what keeps the second original
    distance outside the test after the first distance is admitted. -/
theorem bo_two (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (pair : BNPoints Q e o q d c) : BOIndependent Q e o q a d c A J n := by
  obtain ⟨x,U,y,V,r,t,pt,out,xr,yt,nr,nt,first,second,b,rt,miss⟩ := pair
  have three := count_prime_three w two (an_swap w en)
  have base : BNLaw Q e o (BNBase Q e o q) :=
    bn_lift w (bn_square w) (zr_whole w (.inl three.1)) three.2.1
  have start : BOChain Q e o q a d c A J o (BNBase Q e o q) (BNBase Q e o a) :=
    bo_chain_start am_refl
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have left := bo_left (r:=r) start step ⟨nr,x,U,pt,xr⟩ first
  refine ⟨_,_,bo_left (r:=t) left two ⟨nt,y,V,out,yt⟩ ?_⟩
  intro hit
  obtain ⟨v,rv,yes⟩ := hit.resolve_left second
  exact miss ((bn_same w base (am_congr w rv rt am_refl am_refl)).mp yes)

def BOArithmetic (Q : X → X → Prop) (e o n q a d c A J : X) : Prop :=
  (∀ s L R, BOChain Q e o q a d c A J s L R →
    rc_count Q e o s ∧ BNLaw Q e o L ∧ BNLaw Q e o R) ∧
  BOIndependent Q e o q a d c A J o ∧
  (∀ s t, rc_count Q e o s → IntrinsicSum Q s e t →
    BOIndependent Q e o q a d c A J t → BOIndependent Q e o q a d c A J s) ∧
  (BOIndependent Q e o q a d c A J e ↔
    BOChoice Q e o d c A J (BNBase Q e o q) (BNBase Q e o a)) ∧
  (BNPoints Q e o q d c → BOIndependent Q e o q a d c A J n)

theorem bo_arithmetic (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (qa : IntrinsicSum Q q a o) (hd : rc_count Q e o d) :
    BOArithmetic Q e o n q a d c A J :=
  ⟨fun _ _ _ => bo_law w two en qa hd,bo_zero,fun _ _ => bo_pred w,bo_one w,bo_two w two en⟩

#print axioms bo_one
#print axioms bo_two
#print axioms BOArithmetic
#print axioms bo_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
