import HTLift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

variable {A B C E G J N P' S : X × (α → X)}
variable {U V W Y Z : (X × (α → X)) × (X × (α → X))}

/-- Weight the two existing readings separately, keeping both
    directions of transport fixed. Compare the crossed slots. -/
def HTBalance (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (p q : X) : Prop :=
  ∀ A E B C, HTForth Q e o F R A E → HTBack Q e o F R B C →
    ∀ x y u v, HTRead Q e o F C A x → HTRead Q e o F B E y →
      am_mul Q e o p x u → am_mul Q e o q y v → SameRow Q u v

/-- Two weights may disagree exactly in the absence of any live
    crossed reading. Neither a signed mode nor a line law is used. -/
theorem ht_balance (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (rp : Aligned Q e p) (rq : Aligned Q e q) :
    HTBalance Q e o F R p q ↔ SameRow Q p q ∨
      ∀ A E B C x, HTForth Q e o F R A E → HTBack Q e o F R B C →
        HTRead Q e o F C A x → SameRow Q x o := by
  constructor
  · intro agree
    rcases hs_row_cases w p q with eq|diff
    · exact .inl eq
    right
    intro A E B C x out back ca
    rcases ro_cases w x with blank|live
    · exact blank
    obtain ⟨y,be⟩ := ht_read_total (A:=B) (B:=E) w idx back.1 out.2.1
    have xy := ht_flip w idx out.2.1 back.1 out.1 back.2.1 (out.2.2 _ _ back) x y ca be
    obtain ⟨u,px,_⟩ := am_total w rp x
    obtain ⟨v,qy,_⟩ := am_total w rq y
    have qx := am_move w qy am_refl (am_rev xy) am_refl
    have rx := ht_read_axis w idx ca
    exact (diff ((am_cancel w live (aq_comm w px rx) (aq_comm w qx rx)).mpr
      (agree _ _ _ _ out back x y u v ca be px qy))).elim
  intro test A E B C out back x y u v ca be px qy
  have xy := ht_flip w idx out.2.1 back.1 out.1 back.2.1 (out.2.2 _ _ back) x y ca be
  rcases test with eq|all
  · exact am_congr w px qy eq xy
  have xo := all A E B C x out back ca
  exact am_trans ((am_zero w px).mpr (.inr xo))
    (am_rev ((am_zero w qy).mpr (.inr (am_trans (am_rev xy) xo))))

/-- The original graph test at nonzero displacement supplies a live
    crossing before constructing either paired eigenstate. -/
theorem ht_forced (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (idx : IndexSum Q o I F)
    (dd : am_mul Q e o d d z) (mode : HPMode Q e o K L d I F R φ ρ)
    (live : ¬ SameRow Q d o) (rp : Aligned Q e p) (rq : Aligned Q e q) :
    HTBalance Q e o F R p q ↔ SameRow Q p q := by
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨_,h,_,a,_,_,ih,_,sh,_,_,_,_,hh,az,_⟩ := hp_adjoint w k' l' idx dd mode hi
  obtain ⟨k,ka,_⟩ := ht_normalizer w k' l' idx dd hh az mode
  have back := ht_back w k' l' idx dd hh az ka mode
  have out := ht_original w idx mode.1
  refine (ht_balance w idx rp rq).trans ⟨?_,fun eq => .inl eq⟩
  rintro (eq|all)
  · exact eq
  obtain ⟨m,xx⟩ := index_total (u':=fun j => ap_value Q e o (φ j) (φ j)) w idx
    (fun j _ => by
      obtain ⟨m,mass,_⟩ := ap_total w (φ j) (φ j)
      exact ⟨m,mass⟩)
  obtain ⟨x,hm,_⟩ := am_total w (am_star_axis w sh) m
  have blank := all _ _ _ _ x out back (ht_unit_read (φ:=φ) (ψ:=φ) xx w hm)
  rcases (am_zero w hm).mp blank with ho|mo
  · exact (live ((am_zero w ih).mpr (.inr ho))).elim
  obtain ⟨j,hj,nj⟩ := mode.2.1
  exact (nj ((ht_mass (φ:=φ) w idx xx).2.mp mo j hj)).elim

#print axioms HTBalance
#print axioms ht_balance
#print axioms ht_forced
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
