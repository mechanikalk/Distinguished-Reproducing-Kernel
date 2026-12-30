import OPTrioExact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- A single triple of distinct inputs below the minimum
    recovers the least prime of every selected cofactor. -/
theorem op_trio_roots {S B : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o B h m)
    (all : ∀ a, B a → OPContactFactor Q e o d b S a)
    (apart : ∀ p r q i, S p → S r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r i → (¬ SameRow Q p r) → CountCoprime Q e o q i)
    (dh : Within Q e o d h) (hit : OPDivisorContact Q e o d b S m) :
    ∃ x y z i a l j t k, rc_count Q e o x ∧ rc_count Q e o y ∧ rc_count Q e o z ∧
      Smaller Q e o x m ∧ Smaller Q e o y m ∧ Smaller Q e o z m ∧
      (¬ SameRow Q y x) ∧ (¬ SameRow Q z x) ∧ (¬ SameRow Q z y) ∧ IntrinsicSum Q z x m ∧
      am_mul Q e o x x i ∧ IntrinsicSum Q i e a ∧ am_mul Q e o y y l ∧ IntrinsicSum Q l e j ∧
      am_mul Q e o z z t ∧ IntrinsicSum Q t e k ∧
      CountDvd Q e o m a ∧ CountDvd Q e o m j ∧ CountDvd Q e o m k ∧
      ∀ p q, S p → OPNestRead Q e o d b p q →
        ∃ r, CountDvd Q e o r m ∧ OPTrioExact Q e o q a j k r := by
  obtain ⟨c,v,u,bc,low,hv,nv,ne,ov,root,vc,cop⟩ := op_trio_least w two prod all dh
  obtain ⟨hc,oc,turn⟩ := op_fork_factor w two (all c bc)
  obtain ⟨x,y,z,g,⟨hx,xm,i,a,xx,ie,ma⟩,⟨hy,ym,l,j,yy,le,mj⟩,⟨hz,zm,t,k,zz,te,mk⟩,
    nz,zx,hg,ng,yg,gap,yx,dx,dy⟩ := op_trio_lift w two hv nv ne ov root hc oc turn vc cop
  have om : ¬ CountDvd Q e o d m := by
    intro dm
    have hd := rc_succ (count_one w) two
    have prime : CountPrime Q e o d :=
      ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
        fun _ _ ha hb => factor_two w ha hb two⟩
    exact (count_euclid w prime hv hc.1 vc dm).elim ov oc
  refine ⟨x,y,z,i,a,l,j,t,k,hx,hy,hz,xm,ym,zm,yx,dx,dy,zx,xx,ie,yy,le,zz,te,ma,mj,mk,
    fun _ _ sp pq => op_trio_exact w two prod all apart low hit om hx hz zx xx ie zz te
      ma mj mk ?_ sp pq⟩
  intro r hr miss ra rj rk
  exact op_trio_small w hv hc.1 hy hz nz vc zx hg ng yg gap hr miss xx ie ra yy le rj zz te rk

#print axioms op_trio_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
