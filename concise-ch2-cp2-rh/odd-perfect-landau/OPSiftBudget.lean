import OPSiftCost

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

/-- A list of forbidden prime rows, with two places charged per block
    shorter than that prime. Different primes may use different blocks.
    The empty list admits any remaining allowance. -/
def OPSiftBudget (Q : X → X → Prop) (e o d k : X) (C : X → Prop) (r : X) : Prop :=
  ∀ R : (X → Prop) → X → Prop,
    (∀ (U : X → Prop) x, (∀ a, ¬ U a) → rc_count Q e o x → R U x) →
    (∀ (U V : X → Prop) c m B g j x y, U c →
      (∀ a, V a ↔ U a ∧ ¬ SameRow Q a c) →
      CountPrime Q e o c → rc_count Q e o m → (¬ SameRow Q m o) → Smaller Q e o m c →
      rc_count Q e o B → am_mul Q e o m B g → Within Q e o k g →
      am_mul Q e o d B j → rc_count Q e o x → IntrinsicSum Q x j y → R V x → R U y) →
    R C r

/-- Remove all hits of the forbidden primes. Keep earlier labels attached
    to each surviving mark and its own cofactor. -/
theorem op_sift_filter {F : X} {C S : X → Prop} {A : X → X → Prop}
    (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F)
    (nf : ¬ SameRow Q F o) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (cost : OPSiftBudget Q e o d k C r)
    (hh : rc_count Q e o h) (hr : IntrinsicSum Q h r l)
    (prod : OPRowProduct Q e o S i z) (li : Smaller Q e o l i)
    (all : ∀ p, S p → ∃ q, rc_count Q e o q ∧ OPNestHit Q e o F k v p q ∧ A p q) :
    ∃ T b y, OPRowProduct Q e o T b y ∧ Smaller Q e o h b ∧
      ∀ p, T p → ∃ q, rc_count Q e o q ∧ OPNestHit Q e o F k v p q ∧ A p q ∧
        ∀ c, C c → ¬ CountDvd Q e o c q := by
  refine cost (fun U x => ∀ (S : X → Prop) i z l (A : X → X → Prop),
    IntrinsicSum Q h x l → OPRowProduct Q e o S i z → Smaller Q e o l i →
    (∀ p, S p → ∃ q, rc_count Q e o q ∧ OPNestHit Q e o F k v p q ∧ A p q) →
    ∃ T b y, OPRowProduct Q e o T b y ∧ Smaller Q e o h b ∧
      ∀ p, T p → ∃ q, rc_count Q e o q ∧ OPNestHit Q e o F k v p q ∧ A p q ∧
        ∀ c, U c → ¬ CountDvd Q e o c q) ?_ ?_ S i z l A hr prod li all
  · intro U x empty hx S i z l A lx prod li all
    refine ⟨S,i,z,prod,op_limit_strict w hh (op_row_counts w prod).1 ⟨x,hx,lx⟩ li,?_⟩
    intro p sp
    obtain ⟨q,hq,hit,keep⟩ := all p sp
    exact ⟨q,hq,hit,keep,fun c uc => (empty c uc).elim⟩
  intro U V c m B g j x y _ drop pc hm nm mc hB mb kg db hx xj ih S i z l A ly prod li all
  have cases : ∀ p, S p → (∃ q, rc_count Q e o q ∧ OPNestHit Q e o F k v p q ∧ CountDvd Q e o c q) ∨
      ∃ q, rc_count Q e o q ∧ OPNestHit Q e o F k v p q ∧ A p q ∧ ¬ CountDvd Q e o c q := by
    intro p sp
    obtain ⟨q,hq,hit,keep⟩ := all p sp
    rcases cd_decide w pc.1 hq with yes|no
    · exact .inl ⟨q,hq,hit,yes⟩
    exact .inr ⟨q,hq,hit,keep,no⟩
  obtain ⟨R,T,a,b,t,s,ab,first,rest,left,right⟩ := op_crowd_split w prod cases
  have aj := op_sift_cost_two w two hf nf df fk uv pc hm nm mc hB mb kg db first
    (fun p rp => (left p rp).2)
  obtain ⟨n,hn⟩ := (an_group w).reversible.toProbeSum.total h x
  have nb := (op_bound w (op_row_counts w rest).1 (count_add w hh hx hn)).resolve_left
    fun bn => read_no_back w li (op_limit_add w bn aj (an_swap w ab) (bezout_translate w xj hn ly))
  obtain ⟨E,f',t',rows,large,keep⟩ := ih T b s n (fun p q => A p q ∧ ¬ CountDvd Q e o c q)
    hn rest nb (fun p tp => (right p tp).2)
  refine ⟨E,f',t',rows,large,?_⟩
  intro p ep
  obtain ⟨q,hq,hit,⟨old,miss⟩,clear⟩ := keep p ep
  refine ⟨q,hq,hit,old,?_⟩
  intro a ua aq
  rcases hs_row_cases w a c with eq|diff
  · exact miss (cd_move w aq eq am_refl)
  exact clear a ((drop a).mpr ⟨ua,diff⟩) aq

#print axioms OPSiftBudget
#print axioms op_sift_filter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
