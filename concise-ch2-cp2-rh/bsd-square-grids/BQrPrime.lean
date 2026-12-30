import BQrGate
import BQrFactor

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

/-- Through the square every nonunit avoiding the covered indices
    has just one prime factor, with multiplicity one. -/
theorem bqr_prime (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z) (cover : BACovers Q e o r t)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dz : Within Q e o d z)
    (hit : BQrOuter Q e o t d) : CountPrime Q e o d := by
  obtain ⟨p,hp,m,hm,pm⟩ := count_prime_factor w hd nd hit.2
  have pd : CountDvd Q e o p d := ⟨m,hm,pm⟩
  have mt := bqr_small w hr rr hd dz hp.1
    (fun pr => hit.1 p hp pd (cover p hp.1 hp.2.1 pr)) hm pm
  have nm : ¬ SameRow Q m o := fun mo => nd ((am_zero w pm).mpr (.inr mo))
  have me : SameRow Q m e := by
    refine (hs_row_cases w m e).resolve_right ?_
    intro other
    obtain ⟨q,hq,qm⟩ := count_prime_factor w hm nm other
    exact hit.1 q hq (cd_trans w qm ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩)
      (cd_trans w qm (cover m hm nm mt))
  have dp := am_congr w pm (am_one_right w (cd_axis w hp.1)) am_refl me
  exact ⟨hd,nd,hit.2,fun x y hx hy xy =>
    hp.2.2.2 x y hx hy (am_move w xy am_refl am_refl dp)⟩

/-- For a fresh prime p and n=p m through the square, every prime
    factor of m lies in the support. This also excludes p itself. -/
theorem bqr_inner (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z) (cover : BACovers Q e o r t)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (nz : Within Q e o n z)
    (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p t)
    (hm : rc_count Q e o m) (pm : am_mul Q e o p m n) :
    BFsInside Q e o t m ∧ ¬ CountDvd Q e o p m := by
  have mr := bqr_small w hr rr hn nz hp.1 (fun pr => pt (cover p hp.1 hp.2.1 pr)) hm pm
  have mt := cover m hm (fun mo => nn ((am_zero w pm).mpr (.inr mo))) mr
  exact ⟨fun _ _ qm => cd_trans w qm mt,fun div => pt (cd_trans w div mt)⟩

theorem bqr_unique (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r z) (cover : BACovers Q e o r t)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (nz : Within Q e o n z)
    (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p t) (pn : CountDvd Q e o p n)
    (hq : CountPrime Q e o q) (qt : ¬ CountDvd Q e o q t) (qn : CountDvd Q e o q n) :
    SameRow Q q p := by
  obtain ⟨m,hm,pm⟩ := pn
  have inside := (bqr_inner w hr rr cover hn nn nz hp pt hm pm).1
  exact bhc_prime w hq hp
    ((count_euclid w hq hp.1 hm pm qn).resolve_right (fun qm => qt (inside q hq qm)))

#print axioms bqr_prime
#print axioms bqr_inner
#print axioms bqr_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
