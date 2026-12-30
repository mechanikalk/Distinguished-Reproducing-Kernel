import OPSupply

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

/-- Search the counts through n for a prime whose l-th power divides n.
    When l is positive the prime itself divides that power, so the scan
    cannot miss a contributing prime above its endpoint. -/
theorem op_power_search (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (nn : ¬ SameRow Q n o) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) :
    (∃ p a, CountPrime Q e o p ∧ rpow_at Q e o p l a ∧ CountDvd Q e o a n) ∨
    ¬ ∃ p a, CountPrime Q e o p ∧ rpow_at Q e o p l a ∧ CountDvd Q e o a n := by
  let Found := ∃ p a, CountPrime Q e o p ∧ rpow_at Q e o p l a ∧ CountDvd Q e o a n
  let Miss (x : X) := ∀ p a, SameRow Q x p → CountPrime Q e o p →
    rpow_at Q e o p l a → ¬ CountDvd Q e o a n
  have move : ∀ x y, SameRow Q x y → Miss x → Miss y :=
    fun _ _ xy no p a yp => no p a (am_trans xy yp)
  have test : ∀ x, rc_count Q e o x → Found ∨ Miss x := by
    intro x hx
    rcases hs_row_cases w x o with xo|nx
    · exact .inr (fun _ _ xp hp _ _ => hp.2.1 (am_trans (am_rev xp) xo))
    rcases hs_row_cases w x e with xe|ne
    · exact .inr (fun _ _ xp hp _ _ => hp.2.2.1 (am_trans (am_rev xp) xe))
    rcases count_split w hx nx ne with prime|⟨u,v,hu,hv,uv,ue,ve⟩
    · obtain ⟨b,_,xb,_⟩ := rpow_total w (cd_axis w hx) hl
      have hb := (tally_input w ((multiplicity_power w prime xb x).1 am_refl)).1
      rcases cd_decide w hb hn with bn|miss
      · exact .inl ⟨x,b,prime,xb,bn⟩
      exact .inr (fun _ _ xp _ pa an =>
        miss (cd_move w an (rpow_congr w pa xb (am_rev xp) am_refl) am_refl))
    exact .inr (fun _ _ xp hp _ _ =>
      (hp.2.2.2 u v hu hv (am_move w uv am_refl am_refl xp)).elim ue ve)
  rcases cd_scan w hn Found Miss move test with yes|none
  · exact .inl yes
  right
  rintro ⟨p,a,hp,pow,an⟩
  have pa := (multiplicity_support w hp ((multiplicity_power w hp pow p).1 am_refl)).mpr nl
  have pn := cd_trans w pa an
  exact none p hp.1 (divisor_within w hp.1 nn pn) p a am_refl hp pow an

#print axioms op_power_search
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
