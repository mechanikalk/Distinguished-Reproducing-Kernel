import OPForkDouble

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

/-- A representative below the modulus whose norm contains it. -/
def OPForkRoot (Q : X → X → Prop) (e o m x : X) : Prop :=
  rc_count Q e o x ∧ Smaller Q e o x m ∧
    ∃ a n, am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountDvd Q e o m n

/-- Reflection preserves the root test at any nonunit modulus.
    The original representative is positive, so its complement
    is again strictly below the modulus. -/
theorem op_fork_prime_reflect (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (ne : ¬ SameRow Q m e) (root : OPForkRoot Q e o m x) :
    ∃ y, OPForkRoot Q e o m y ∧ IntrinsicSum Q x y m := by
  obtain ⟨hx,⟨y,hy,_,xy⟩,a,n,xx,ae,mn⟩ := root
  have nx : ¬ SameRow Q x o := by
    intro xo
    have ao := (am_zero w xx).mpr (.inl xo)
    have en := (rc_add_zero w ao).mp (an_swap w ae)
    obtain ⟨u,hu,mu⟩ := cd_move w mn am_refl (am_rev en)
    exact ne (factor_one w hm hu mu).1
  obtain ⟨c,_,yy⟩ := cd_mul w hy hy
  obtain ⟨s,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  exact ⟨y,⟨hy,⟨x,hx,nx,an_swap w xy⟩,c,s,yy,ce,op_mirror w hm hx hy xy xx ae yy ce mn⟩,xy⟩

/-- At an odd prime admitting a turn root, there are exactly
    two root rows. An even root is unique. Every odd root has
    that even root as its complement. -/
theorem op_fork_prime (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p) (root : TurnRoot Q e o p) :
    ∃ x y, OPForkRoot Q e o p x ∧ OPForkRoot Q e o p y ∧ IntrinsicSum Q x y p ∧
      (¬ SameRow Q x y) ∧ ∀ z, OPForkRoot Q e o p z → SameRow Q z x ∨ SameRow Q z y := by
  obtain ⟨x,a,b,hx,_,dx,xp,xx,ae,pb,only⟩ := op_single_root w two hp odd root
  have left : OPForkRoot Q e o p x := ⟨hx,xp,a,b,xx,ae,pb⟩
  obtain ⟨y,right,xy⟩ := op_fork_prime_reflect w hp.1 hp.2.2.1 left
  have diff : ¬ SameRow Q x y := fun eq => odd (cd_add w dx (cd_move w dx am_refl eq) xy)
  refine ⟨x,y,left,right,xy,diff,?_⟩
  intro z hit
  have hd := rc_succ (count_one w) two
  rcases cd_decide w hd hit.1 with dz|oz
  · obtain ⟨hz,zp,c,s,zz,ce,ps⟩ := hit
    exact .inl (only z c s hz dz zp zz ce ps)
  obtain ⟨r,⟨hr,rp,c,s,rr,ce,ps⟩,zr⟩ := op_fork_prime_reflect w hp.1 hp.2.2.1 hit
  have dr := residue_gap_dvd w hd hr zr
    (residue_trans w hd (op_odd w two hit.1 oz) (residue_symm (op_odd w two hp.1 odd)))
  have rx := only r c s hr dr rp rr ce ps
  exact .inr ((an_group w).cancel ((ag_rows w rx am_refl am_refl).mp (an_swap w zr)) xy am_refl)

#print axioms OPForkRoot
#print axioms op_fork_prime_reflect
#print axioms op_fork_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
