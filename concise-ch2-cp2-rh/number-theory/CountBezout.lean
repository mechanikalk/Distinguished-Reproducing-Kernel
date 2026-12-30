import CountEuclid

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g i j k l m n p q r s t u v x y z : X}

def CountCoprime (Q : X → X → Prop) (e o a d : X) : Prop :=
  ∀ c, rc_count Q e o c → CountDvd Q e o c a → CountDvd Q e o c d → SameRow Q c e

/-- The two multiples differ by g. The disjunction records the sign,
    keeping both coefficients in the counting rows. -/
def CountBezout (Q : X → X → Prop) (e o a d g : X) : Prop :=
  ∃ x y s t, rc_count Q e o x ∧ rc_count Q e o y ∧
    am_mul Q e o a x s ∧ am_mul Q e o d y t ∧
    (IntrinsicSum Q s g t ∨ IntrinsicSum Q t g s)

theorem bezout_translate (w : rw_marked Q e o f M D P)
    (sg : IntrinsicSum Q s g t) (us : IntrinsicSum Q u s v) (ut : IntrinsicSum Q u t z) :
    IntrinsicSum Q v g z :=
  an_swap w (az_rotate w (an_swap w sg) (an_swap w us) (an_swap w ut))

/-- If m = n q + r, add n q y to both multiples n x and r y.
    They become n (q y + x) and m y with the same gap. -/
theorem bezout_step (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n) (hq : rc_count Q e o q)
    (nq : am_mul Q e o n q p) (pr : IntrinsicSum Q p r m)
    (prev : CountBezout Q e o n r g) : CountBezout Q e o m n g := by
  obtain ⟨x,y,s,t,hx,hy,nx,ry,gap⟩ := prev
  obtain ⟨d,hd,qy⟩ := cd_mul w hq hy
  obtain ⟨u,_,nd⟩ := cd_mul w hn hd
  obtain ⟨i,dx⟩ := (an_group w).reversible.toProbeSum.total d x
  have hi := count_add w hd hx dx
  obtain ⟨j,_,ni⟩ := cd_mul w hn hi
  obtain ⟨z,_,my⟩ := cd_mul w hm hy
  have us := ag_distrib w dx nd nx ni
  have ut := ad_right w (an_group w) pr (am_compose w nq qy nd) ry my
  refine ⟨y,i,z,j,hy,hi,my,ni,?_⟩
  rcases gap with sg|tg
  · exact .inr (bezout_translate w sg us ut)
  exact .inl (bezout_translate w tg ut us)

/-- The Euclidean descent preserves the common divisors. Lifting its
    terminal equality back through every division gives coefficients. -/
theorem count_bezout (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hd : rc_count Q e o d)
    (gcd : CountGCD Q e o a d g) : CountBezout Q e o a d g := by
  let Goal (n : X) := ∀ m, rc_count Q e o m → CountDvd Q e o g m → CountDvd Q e o g n →
    (∀ c, rc_count Q e o c → CountDvd Q e o c m → CountDvd Q e o c n → CountDvd Q e o c g) →
      CountBezout Q e o m n g
  refine row_count_descent w Goal ?_ hd a ha gcd.2.1 gcd.2.2.1 (fun _ => count_greatest w gcd)
  intro n hn ih m hm gm gn greatest
  rcases hs_row_cases w n o with no|nn
  · have mg := cd_antisymm w (greatest m hm (cd_self w hm) (cd_zero w hm no)) gm
    exact ⟨e,o,g,o,count_one w,rc_null am_refl,
      am_move w (am_one_right w (cd_axis w hm)) am_refl am_refl mg,
      am_zero_right w (cd_axis w hn),.inr ((an_group w).reversible.toProbeSum.zero (ra_origin w) g).1⟩
  obtain ⟨q,p,r,b,hq,nq,pr,hr,hb,rb,nb⟩ := count_remainder w hm hn nn
  have np : CountDvd Q e o n p := ⟨q,hq,nq⟩
  have gr := cd_diff w gcd.1 hr (cd_trans w gn np) gm pr
  apply bezout_step w hm hn hq nq pr
  apply ih r hr ⟨b,hb,nb,rb⟩ n hn gn gr
  exact fun c hc cn cr => greatest c hc (cd_add w (cd_trans w cn np) cr pr) cn

theorem count_coprime_bezout (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hd : rc_count Q e o d) :
    CountCoprime Q e o a d ↔ CountBezout Q e o a d e := by
  constructor
  · intro cop
    obtain ⟨g,gcd⟩ := count_gcd w ha hd
    have ge := cop g gcd.1 gcd.2.1 gcd.2.2.1
    obtain ⟨x,y,s,t,hx,hy,ax,dy,gap⟩ := count_bezout w ha hd gcd
    refine ⟨x,y,s,t,hx,hy,ax,dy,?_⟩
    rcases gap with sg|tg
    · exact .inl ((ag_rows w am_refl ge am_refl).mp sg)
    exact .inr ((ag_rows w am_refl ge am_refl).mp tg)
  rintro ⟨x,y,s,t,hx,hy,ax,dy,gap⟩ c hc ca cd
  have cs := cd_trans w ca ⟨x,hx,ax⟩
  have ct := cd_trans w cd ⟨y,hy,dy⟩
  have ce : CountDvd Q e o c e := by
    rcases gap with se|te
    · exact cd_diff w hc (count_one w) cs ct se
    exact cd_diff w hc (count_one w) ct cs te
  obtain ⟨k,hk,ck⟩ := ce
  exact (factor_one w hc hk ck).1

#print axioms CountCoprime
#print axioms CountBezout
#print axioms bezout_translate
#print axioms bezout_step
#print axioms count_bezout
#print axioms count_coprime_bezout
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
