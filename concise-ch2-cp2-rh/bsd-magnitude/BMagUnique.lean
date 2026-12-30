import BLfReturn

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

/-- For n=c*d, the prime blocks with blank first entry are exactly
    those in d. Read each such block twice, obtaining m=n*d. -/
def BMagPair (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (n m d : X) : Prop :=
  rc_count Q e o n ∧ ¬ SameRow Q n o ∧ rc_count Q e o d ∧ am_mul Q e o n d m ∧
    ∃ c, rc_count Q e o c ∧ am_mul Q e o c d n ∧
      (∀ p x, CountPrime Q e o p → CountDvd Q e o p c → F p x → ¬ SameRow Q x o) ∧
      (∀ p x, CountPrime Q e o p → CountDvd Q e o p d → F p x → SameRow Q x o)

/-- Every prime of c misses the doubled part of a second presentation
    of the same output. Thus c divides its undoubled part. -/
theorem bmag_common (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hd : rc_count Q e o d) (ha : rc_count Q e o a)
    (live : ∀ p x, CountPrime Q e o p → CountDvd Q e o p c → F p x → ¬ SameRow Q x o)
    (blank : ∀ p x, CountPrime Q e o p → CountDvd Q e o p d → F p x → SameRow Q x o)
    (ad : am_mul Q e o a d n) (nd : am_mul Q e o n d m) (cm : CountDvd Q e o c m) :
    CountDvd Q e o c a := by
  have cop : CountCoprime Q e o c d := by
    intro u hu uc ud
    obtain ⟨_,_,uy⟩ := id uc
    have nu := fun uo => nc ((am_zero w uy).mpr (.inl uo))
    refine (hs_row_cases w u e).resolve_right ?_
    intro ne
    obtain ⟨p,hp,pu⟩ := count_prime_factor w hu nu ne
    obtain ⟨x,px⟩ := data.1 p hp.1 hp.2.1
    exact live p x hp (cd_trans w pu uc) px (blank p x hp (cd_trans w pu ud) px)
  have hn := count_mul w ha hd ad
  exact bf_count_cancel w hc hd ha cop (aq_comm w ad (cd_axis w hd))
    (bf_count_cancel w hc hd hn cop (aq_comm w nd (cd_axis w hd)) cm)

/-- The original index is recovered uniquely. No two charges enter
    the same coefficient, even with different row representatives. -/
theorem bmag_unique (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (left : BMagPair Q e o F x a u)
    (right : BMagPair Q e o F y b v) (ab : SameRow Q a b) : SameRow Q x y := by
  obtain ⟨hx,nx,hu,xu,c,hc,cu,first,blank⟩ := left
  obtain ⟨hy,ny,hv,yv,d,hd,dv,second,zero⟩ := right
  have nc := fun co => nx ((am_zero w cu).mpr (.inl co))
  have nd := fun do' => ny ((am_zero w dv).mpr (.inl do'))
  obtain ⟨l,hl,uu⟩ := cd_mul w hu hu
  obtain ⟨r,hr,vv⟩ := cd_mul w hv hv
  have cl := bhc_assoc w cu uu xu
  have dr := bhc_assoc w dv vv yv
  have cd := cd_antisymm w
    (bmag_common w data hc nc hv hd first zero dv yv (cd_move w ⟨l,hl,cl⟩ am_refl ab))
    (bmag_common w data hd nd hu hc second blank cu xu (cd_move w ⟨r,hr,dr⟩ am_refl (am_rev ab)))
  have lr := (am_cancel w nc cl (am_move w dr (am_rev cd) am_refl am_refl)).mpr ab
  have nu := fun uo => nx ((am_zero w cu).mpr (.inr uo))
  have nv := fun vo => ny ((am_zero w dv).mpr (.inr vo))
  have uu' := am_move w uu am_refl am_refl lr
  have uv := count_bound_antisymm w
    (bk_upper w (bb_square_root w (.inl hu) hv nv uu' vv (bo_inside w)))
    (bk_upper w (bb_square_root w (.inl hv) hu nu vv uu' (bo_inside w)))
  exact am_congr w cu dv cd uv

#print axioms BMagPair
#print axioms bmag_common
#print axioms bmag_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
