import OPOrbitShort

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

/-- A family of prime rows assigned distinct labels below b contains
    at most b rows. A label search may instead supply C. Remove one
    prime and redirect the last label to the label it vacates. -/
theorem op_orbit_inject {S : X → Prop} (w : rw_marked Q e o f M D P)
    (C : Prop) (hb : rc_count Q e o b) (prod : OPRowProduct Q e o S h y)
    (all : ∀ q, S q → CountPrime Q e o q) (F : X → X → Prop)
    (label : ∀ q, S q → C ∨ ∃ i, rc_count Q e o i ∧ Smaller Q e o i b ∧ F q i)
    (only : ∀ q p i j, S q → S p → F q i → F p j → SameRow Q i j → SameRow Q q p) :
    C ∨ Within Q e o h b := by
  refine rc_induct hb (fun b => ∀ (U : X → Prop) i x, OPRowProduct Q e o U i x →
    (∀ q, U q → CountPrime Q e o q) → ∀ F : X → X → Prop,
    (∀ q, U q → C ∨ ∃ c, rc_count Q e o c ∧ Smaller Q e o c b ∧ F q c) →
    (∀ q p c d, U q → U p → F q c → F p d → SameRow Q c d → SameRow Q q p) →
    C ∨ Within Q e o i b) ?_ ?_ S h y prod all F label only
  · intro b bo U i x rows _ F labels _
    rcases hs_row_cases w i o with io|ni
    · exact .inr ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans io (am_rev bo))⟩
    obtain ⟨p,hit⟩ := op_crowd_row rows ni
    rcases labels p hit with done'|⟨c,hc,⟨v,hv,nv,cv⟩,_⟩
    · exact .inl done'
    exact (nv (ro_proper w (roc_nonnegative w hc) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl bo).mp cv)).2).elim
  intro a b ha ih ab U i x rows primes F labels inj
  rcases hs_row_cases w i o with io|ni
  · exact .inr ⟨b,rc_succ ha ab,an_swap w ((rc_add_zero w io).mpr am_refl)⟩
  obtain ⟨p,hit⟩ := op_crowd_row rows ni
  obtain ⟨V,j,z,drop,rest,ji,_⟩ := op_row_strip w rows hit (primes p hit).1
  rcases labels p hit with done'|⟨l,hl,lb,pl⟩
  · exact .inl done'
  let G : X → X → Prop := fun q c =>
    (F q c ∧ ¬ SameRow Q c l) ∨ (SameRow Q c l ∧ ∃ d, F q d ∧ SameRow Q d a)
  have supply : ∀ q, V q → C ∨ ∃ c, rc_count Q e o c ∧ Smaller Q e o c a ∧ G q c := by
    intro q vq
    obtain ⟨uq,diff⟩ := (drop q).mp vq
    rcases labels q uq with done'|⟨c,hc,cb,qc⟩
    · exact .inl done'
    have cl : ¬ SameRow Q c l := fun eq => diff (inj q p c l uq hit qc pl eq)
    rcases op_box_last w ab cb with ca|ca
    · exact .inr ⟨c,hc,ca,.inl ⟨qc,cl⟩⟩
    have la := (op_box_last w ab lb).resolve_right (fun eq => cl (am_trans ca (am_rev eq)))
    exact .inr ⟨l,hl,la,.inr ⟨am_refl,c,qc,ca⟩⟩
  have unique : ∀ q r c d, V q → V r → G q c → G r d → SameRow Q c d → SameRow Q q r := by
    intro q r c d vq vr qc rd cd
    have uq := ((drop q).mp vq).1
    have ur := ((drop r).mp vr).1
    rcases qc with ⟨fc,cl⟩|⟨cl,t,ft,ta⟩
    · rcases rd with ⟨fd,_⟩|⟨dl,_⟩
      · exact inj q r c d uq ur fc fd cd
      exact (cl (am_trans cd dl)).elim
    rcases rd with ⟨_,dl⟩|⟨_,u,fu,ua⟩
    · exact (dl (am_trans (am_rev cd) cl)).elim
    exact inj q r t u uq ur ft fu (am_trans ta (am_rev ua))
  rcases ih V j z rest (fun q vq => primes q ((drop q).mp vq).1) G supply unique with done'|ja
  · exact .inl done'
  exact .inr ((op_shift w (an_swap w ji) (an_swap w ab)).mpr ja)

#print axioms op_orbit_inject
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
