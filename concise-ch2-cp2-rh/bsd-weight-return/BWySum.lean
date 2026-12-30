import BWsStep
import BLjBasic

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Pointwise addition of two scans at the very same index. -/
def BWySum (Q : X → X → Prop) (F G : X → X → Prop) (d z : X) : Prop :=
  ∃ x y, F d x ∧ G d y ∧ IntrinsicSum Q x y z

theorem bwy_sum (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (dst : BOData Q e o G) :
    BOData Q e o (BWySum Q F G) := by
  refine ⟨?_,?_,?_⟩
  · intro d hd nd
    obtain ⟨x,dx⟩ := src.1 d hd nd
    obtain ⟨y,dy⟩ := dst.1 d hd nd
    obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
    exact ⟨z,x,y,dx,dy,xy⟩
  · rintro d z hd nd ⟨x,y,dx,dy,xy⟩
    exact whole_add w (src.2.1 d x hd nd dx) (dst.2.1 d y hd nd dy) xy
  rintro a b u v ha na ab ⟨x,y,ax,ay,xy⟩ ⟨r,s,br,bs,rs⟩
  exact (an_group w).single ((ag_rows w (src.2.2 a b x r ha na ab ax br)
    (dst.2.2 a b y s ha na ab ay bs) am_refl).mp xy) rs

theorem bwy_scan (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (dst : BOData Q e o G)
    (left : BOScan Q e o F o n x) (right : BOScan Q e o G o n y)
    (total : BOScan Q e o (BWySum Q F G) o n z) : IntrinsicSum Q x y z := by
  refine bk_sum w dst (bwy_sum w src dst) ?_ left right total
  rintro d a b c hd nd da db ⟨u,v,du,dv,uv⟩
  exact (ag_rows w (src.2.2 d d u a hd nd am_refl du da)
    (dst.2.2 d d v b hd nd am_refl dv db) am_refl).mp uv

/-- The successor power determines the source power in the same column. -/
theorem bwy_inj (w : rw_marked Q e o f M D P)
    (left : BWsNext Q e o a x) (right : BWsNext Q e o b y)
    (ab : SameRow Q a b) : SameRow Q x y := by
  obtain ⟨p,k,hp,px,_,pa⟩ := left
  obtain ⟨q,_,hq,qy,_,qb⟩ := right
  obtain ⟨j,kj⟩ := (an_group w).reversible.toProbeSum.total k e
  have pq := bnp_power_prime w hp (rpow_succ px kj pa) hq
    (cd_move w ⟨y,bmo_count w hq.1 qy,qb⟩ am_refl (am_rev ab))
  exact (am_cancel w hp.2.1 pa (am_move w qb (am_rev pq) am_refl am_refl)).mpr ab

theorem bwy_room (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n m)
    (nd : ¬ SameRow Q d o) (dn : Within Q e o d n)
    (hp : CountPrime Q e o p) (div : CountDvd Q e o p d)
    (pd : am_mul Q e o p d a) : Within Q e o a m := by
  obtain ⟨z,_,pn⟩ := cd_mul w hp.1 hn
  exact within_trans w (be_mono w hp.1 dn pd pn)
    (be_mono w hn (within_trans w (divisor_within w hp.1 nd div) dn)
      (aq_comm w pn (cd_axis w hn)) nn)

#print axioms BWySum
#print axioms bwy_sum
#print axioms bwy_scan
#print axioms bwy_inj
#print axioms bwy_room
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
