import CountEuclid
import CountResidue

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

/-- Division decides existence of a count quotient. -/
theorem cd_decide (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hx : rc_count Q e o x) :
    CountDvd Q e o d x ∨ ¬ CountDvd Q e o d x := by
  rcases hs_row_cases w x o with xo|nx
  · exact .inl (cd_zero w hd xo)
  rcases hs_row_cases w d o with do'|nd
  · right
    rintro ⟨_,_,dk⟩
    exact nx ((am_zero w dk).mpr (.inl do'))
  obtain ⟨q,r,qr⟩ := residue_exists w hx hd nd
  rcases hs_row_cases w r o with ro|nr
  · obtain ⟨hq,_,_,a,dq,ar⟩ := qr
    exact .inl ⟨q,hq,am_move w dq am_refl am_refl ((rc_add_zero w ro).mp ar)⟩
  right
  rintro ⟨t,ht,dt⟩
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact nr (residue_unique w hd qr
    (show CountDivision Q e o d x t o from
      ⟨ht,rc_null am_refl,⟨d,hd,nd,(zero d).1⟩,x,dt,(zero x).2⟩)).2

/-- A test at each count either supplies the common goal G or certifies
    the local property R. Induction retains all previous certificates. -/
theorem cd_scan (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (G : Prop) (R : X → Prop)
    (move : ∀ x y, SameRow Q x y → R x → R y)
    (test : ∀ x, rc_count Q e o x → G ∨ R x) :
    G ∨ ∀ x, rc_count Q e o x → Within Q e o x n → R x := by
  refine rc_induct hn (fun a => G ∨ ∀ x, rc_count Q e o x → Within Q e o x a → R x) ?_ ?_
  · intro a ao
    have ha : rc_count Q e o a := rc_null ao
    rcases test a ha with done'|ok
    · exact .inl done'
    right
    rintro x hx ⟨v,hv,xv⟩
    have xo := (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl ao).mp xv)).1
    exact move a x (am_trans ao (am_rev xo)) ok
  intro a b ha ih ab
  rcases ih with done'|prev
  · exact .inl done'
  have hb := rc_succ ha ab
  rcases test b hb with done'|ok
  · exact .inl done'
  right
  rintro x hx ⟨v,hv,xv⟩
  rcases rc_cases hv with vo|⟨c,hc,cv⟩
  · exact move b x (am_rev ((rc_add_zero w vo).mp xv)) ok
  obtain ⟨t,xc⟩ := (an_group w).reversible.toProbeSum.total x c
  have ta := rc_injective w ((rc_add_step w cv xc).mp xv) ab am_refl
  exact prev x hx ⟨c,hc,(ag_rows w am_refl am_refl ta).mp xc⟩


theorem count_split (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o) (uz : ¬ SameRow Q z e) :
    CountPrime Q e o z ∨ ∃ x y, rc_count Q e o x ∧ rc_count Q e o y ∧
      am_mul Q e o x y z ∧ (¬ SameRow Q x e) ∧ ¬ SameRow Q y e := by
  let Split := ∃ x y, rc_count Q e o x ∧ rc_count Q e o y ∧
    am_mul Q e o x y z ∧ (¬ SameRow Q x e) ∧ ¬ SameRow Q y e
  let Pass (x : X) := ∀ y, rc_count Q e o y → am_mul Q e o x y z →
    SameRow Q x e ∨ SameRow Q y e
  have move : ∀ a b, SameRow Q a b → Pass a → Pass b := by
    intro a b ab test y hy by'
    rcases test y hy (am_move w by' (am_rev ab) am_refl am_refl) with ae|ye
    · exact .inl (am_trans (am_rev ab) ae)
    exact .inr ye
  have test : ∀ x, rc_count Q e o x → Split ∨ Pass x := by
    intro x hx
    rcases hs_row_cases w x e with xe|ux
    · exact .inr (fun _ _ _ => .inl xe)
    rcases cd_decide w hx hz with ⟨y,hy,xy⟩|no
    · rcases hs_row_cases w y e with ye|uy
      · have nx := fun r => nz ((am_zero w xy).mpr (.inl r))
        exact .inr (fun _ _ xt => .inr (am_trans ((am_cancel w nx xt xy).mpr am_refl) ye))
      exact .inl ⟨x,y,hx,hy,xy,ux,uy⟩
    exact .inr (fun y hy xy => (no ⟨y,hy,xy⟩).elim)
  rcases cd_scan w hz Split Pass move test with yes|none
  · exact .inr yes
  refine .inl ⟨hz,nz,uz,?_⟩
  intro x y hx hy xy
  rcases hs_row_cases w y e with ye|uy
  · exact .inr ye
  obtain ⟨v,hv,_,xv⟩ := cd_drop w hx hy nz xy uy
  exact none x hx ⟨v,hv,xv⟩ y hy xy


theorem count_prime_factor (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (nx : ¬ SameRow Q x o) (ux : ¬ SameRow Q x e) :
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p x := by
  refine row_count_descent w (fun z => (¬ SameRow Q z o) → (¬ SameRow Q z e) →
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p z) ?_ hx nx ux
  intro z hz ih nz uz
  rcases count_split w hz nz uz with prime|⟨a,b,ha,hb,ab,ua,ub⟩
  · exact ⟨z,prime,cd_self w hz⟩
  obtain ⟨p,hp,pa⟩ := ih a ha (cd_drop w ha hb nz ab ub)
    (fun ao => nz ((am_zero w ab).mpr (.inl ao))) ua
  exact ⟨p,hp,cd_trans w pa ⟨b,hb,ab⟩⟩

theorem count_prime_induction (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (nx : ¬ SameRow Q x o) (S : X → Prop) (one : ∀ a, SameRow Q a e → S a)
    (step : ∀ p a b, CountPrime Q e o p → rc_count Q e o a → (¬ SameRow Q a o) →
      S a → am_mul Q e o p a b → S b) : S x := by
  refine row_count_descent w (fun z => (¬ SameRow Q z o) → S z) ?_ hx nx
  intro z hz ih nz
  rcases hs_row_cases w z e with ze|uz
  · exact one z ze
  obtain ⟨p,hp,a,ha,pa⟩ := count_prime_factor w hz nz uz
  have lt := cd_drop w ha hp.1 nz (aq_comm w pa (cd_axis w ha)) hp.2.2.1
  have na := fun ao => nz ((am_zero w pa).mpr (.inr ao))
  exact step p a z hp ha na (ih a ha lt na) pa

#print axioms cd_decide
#print axioms cd_scan
#print axioms count_split
#print axioms count_prime_factor
#print axioms count_prime_induction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
