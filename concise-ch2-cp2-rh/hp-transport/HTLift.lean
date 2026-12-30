import HTEigen
import HTPositive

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

/-- Invert the signed reading only where it is live. At zero the
    response is already blank on every tested coordinate. -/
theorem ht_normalizer (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (idx : IndexSum Q o I F)
    (dd : am_mul Q e o d d z) (hh : am_mul Q e o h h a) (az : IntrinsicSum Q a z o)
    (mode : HPMode Q e o K L d I F R φ ρ) :
    ∃ k, am_mul Q e o k a h ∧
      (am_mul Q e o h k e ∨ ∀ j, I j → SameRow Q (ρ j) o) := by
  have rh := ad_axis w hh
  rcases ro_cases w h with blank|live
  · have ao := (am_zero w hh).mpr (.inl blank)
    have zo := (rc_add_zero w ao).mp (an_swap w az)
    obtain ⟨A,m,B,rr,_,zm,ab⟩ := hp_mixed (ρ:=ρ) (φ:=φ) (σ:=ρ) (ψ:=φ)
      w k' l' dd idx (mode.2.2 φ ρ mode.1)
    have bo := (am_zero w zm).mpr (.inl zo)
    exact ⟨o,am_move w am_zero_left am_refl am_refl (am_rev blank),
      .inr ((ht_mass (φ:=ρ) w idx rr).2.mp ((rc_add_zero w bo).mp ab))⟩
  obtain ⟨k,kh⟩ := ap_divide w rh am_unit live
  obtain ⟨v,ka,_⟩ := am_total w (ad_axis w kh) a
  exact ⟨k,am_move w ka am_refl am_refl (am_rev (am_assoc w kh hh am_one_left ka)),
    .inl (am_reverse w kh)⟩

/-- The same mixed test at each member turns the original response
    into the required reverse column. -/
theorem ht_back (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (idx : IndexSum Q o I F)
    (dd : am_mul Q e o d d z) (hh : am_mul Q e o h h a) (az : IntrinsicSum Q a z o)
    (ka : am_mul Q e o k a h) (mode : HPMode Q e o K L d I F R φ ρ) :
    HTBack Q e o F R (k,ρ) (h,φ) := by
  have rh := ad_axis w hh
  refine ⟨ad_axis w ka,rh,?_⟩
  intro ψ σ mem u v left right
  obtain ⟨A,m,B,rs,xy,zm,ab⟩ := hp_mixed (ρ:=ρ) (φ:=φ) (σ:=σ) (ψ:=ψ)
    w k' l' dd idx (mode.2.2 ψ σ mem)
  obtain ⟨p,ap,_⟩ := am_total w (am_closed w hh rh) m
  have pb := ad_right w (an_group w) az ap zm am_zero_left
  have am := am_move w ap am_refl am_refl (an_unique w (an_swap w pb) (an_swap w ab))
  obtain ⟨b,hm,_⟩ := am_total w rh m
  obtain ⟨c,kA,_⟩ := am_total w (ad_axis w ka) A
  have ub := ht_read_single w idx left (ht_unit_read (φ:=φ) (ψ:=ψ) xy w hm)
  have vc := ht_read_single w idx right (ht_unit_read (φ:=ρ) (ψ:=σ) rs w kA)
  exact am_trans ub (am_trans (am_assoc w ka am hm kA) (am_rev vc))

/-- Keep the input and a normalized response, on the common relation
    defined before any mode was specified. -/
theorem ht_lift (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (idx : IndexSum Q o I F)
    (dd : am_mul Q e o d d z) (hh : am_mul Q e o h h a) (az : IntrinsicSum Q a z o)
    (mode : HPMode Q e o K L d I F R φ ρ) :
    ∃ k, HTEigen Q e o F R h ((e,φ),(k,ρ)) ((h,φ),(e,ρ)) := by
  obtain ⟨k,ka,branch⟩ := ht_normalizer w k' l' idx dd hh az mode
  have back := ht_back w k' l' idx dd hh az ka mode
  have rh := ad_axis w hh
  refine ⟨k,⟨ht_original w idx mode.1,back⟩,
    ht_live (B:=(k,ρ)) w idx mode.2.1 back.1,?_⟩
  rintro W _ u v ⟨p,q,a₁,b₁,pq⟩ ⟨r,t,a₂,b₂,rt⟩
  obtain ⟨i,hi,_⟩ := am_total w rh p
  obtain ⟨j,hj,_⟩ := am_total w rh q
  have ir := ht_read_single w idx (ht_read_scale w (am_one_right w rh) a₁ hi) a₂
  have jt : SameRow Q j t := by
    rcases branch with inv|blank
    · exact ht_read_single w idx (ht_read_scale w inv b₁ hj) b₂
    exact am_trans ((am_zero w hj).mpr (.inr (ht_blank (φ:=ρ) w idx blank b₁)))
      (am_rev (ht_blank (φ:=ρ) w idx blank b₂))
  obtain ⟨l,hl,_⟩ := am_total w rh u
  have lv := (an_group w).single ((ag_rows w ir jt am_refl).mp (ag_distrib w pq hi hj hl)) rt
  exact am_move w hl am_refl am_refl lv

#print axioms ht_normalizer
#print axioms ht_back
#print axioms ht_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
