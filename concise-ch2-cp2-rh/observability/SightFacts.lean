import SightScale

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

/-- A proposition about a scalar cannot depend on its name. -/
def ScalarFact (Q : X → X → Prop) (e : X) (A : X → Prop) : Prop :=
  ∀ r s, Aligned Q e r → SameRow Q r s → (A r ↔ A s)

/-- The proposition can be read using only the two returned labels.
    The same predicate of labels must work for all input points. -/
def SingleFact (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (A : X → Prop) : Prop :=
  ∃ B : X → X → Prop, ∀ x y a k l, ap_value Q e o x y a → K x y k → L x y l →
    (B k l ↔ A a)

/-- Readability with the two extra labels from doubling the first argument. -/
def DoubleFact (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (A : X → Prop) : Prop :=
  ∃ B : X → X → X → X → Prop, ∀ k l m n a, DoubleProbe Q e o K L k l m n a →
    (B k l m n ↔ A a)

/-- If two pairs are opposite and have the same product, the second
    must be the first in one order or the other, up to row equality. -/
theorem sight_exchange (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b o) (prod : am_mul Q e o a b n)
    (rs : IntrinsicSum Q r s o) (mul : am_mul Q e o r s n) :
    (SameRow Q a r ∧ SameRow Q b s) ∨ (SameRow Q b r ∧ SameRow Q a s) := by
  obtain ⟨_,aa,_⟩ := am_total w (ad_axis w prod) a
  obtain ⟨_,rr,_⟩ := am_total w (ad_axis w mul) r
  have left := ag_distrib w (an_swap w ab) prod aa (am_zero_right w (ad_axis w prod))
  have right := ag_distrib w (an_swap w rs) mul rr (am_zero_right w (ad_axis w mul))
  rcases rr_square_split w aa (am_move w rr am_refl am_refl (an_unique w right left)) with ar|ar
  · exact .inl ⟨ar,an_unique w ((ag_rows w ar am_refl am_refl).mp ab) rs⟩
  exact .inr ⟨an_unique w ab ar,an_unique w (an_swap w ar) rs⟩

variable (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
include w kc lc

/-- The four labels express exactly the propositions on scalar rows. Every
    row occurs, by reading it against the unit. No decision oracle is used. -/
theorem sight_double_fact (A : X → Prop) :
    DoubleFact Q e o K L A ↔ ScalarFact Q e A := by
  constructor
  · rintro ⟨B,read⟩ r s ar eq
    obtain ⟨p,rr⟩ := (an_group w).reversible.toProbeSum.total r r
    obtain ⟨⟨k,rk,_⟩,l,rl,_⟩ := ac_total w r e
    obtain ⟨⟨m,pm,_⟩,n,pn,_⟩ := ac_total w p e
    have fill {z : X} (hz : ap_value Q e o r e z) : DoubleProbe Q e o K L k l m n z :=
      ⟨r,e,p,rr,(kc _ _ _).mpr rk,(lc _ _ _).mpr rl,(kc _ _ _).mpr pm,(lc _ _ _).mpr pn,hz⟩
    have re := ap_scalar w ar
    exact (read _ _ _ _ _ (fill re)).symm.trans
      (read _ _ _ _ _ (fill (ap_compat w re am_refl am_refl eq)))
  intro stable
  refine ⟨fun k l m n => ∃ r, DoubleProbe Q e o K L k l m n r ∧ A r,?_⟩
  intro k l m n a ha
  constructor
  · rintro ⟨r,hr,yes⟩
    have eq := probe_match w kc lc hr ha
    obtain ⟨_,_,_,_,_,_,_,_,value⟩ := hr
    exact (stable r a value.1 eq).mp yes
  exact fun yes => ⟨a,ha,yes⟩

/-- Only one pair of scalar rows needs checking, and the same pair works
    simultaneously for all propositions. -/
theorem sight_single_fact (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n)
    (ab : IntrinsicSum Q a b o) (prod : am_mul Q e o a b n)
    (xy : ap_value Q e o x y a) (yx : ap_value Q e o y x b)
    (xk : K x y k) (xl : L x y l) (yk : K y x k) (yl : L y x l) (A : X → Prop) :
    SingleFact Q e o K L A ↔ DoubleFact Q e o K L A ∧ (A a ↔ A b) := by
  constructor
  · rintro ⟨B,read⟩
    refine ⟨⟨fun i j _ _ => B i j,?_⟩,
      (read _ _ _ _ _ xy xk xl).symm.trans (read _ _ _ _ _ yx yk yl)⟩
    rintro i j m h z ⟨u,v,_,_,ui,uj,_,_,uv⟩
    exact read u v z i j uv ui uj
  rintro ⟨both,abtest⟩
  have stable := (sight_double_fact w kc lc A).mp both
  refine ⟨fun i j => ∃ u v r, ap_value Q e o u v r ∧ K u v i ∧ L u v j ∧ A r,?_⟩
  intro p q s i j pq pi pj
  constructor
  · rintro ⟨u,v,r,uv,ui,uj,yes⟩
    have hit : hs_match K L u v p q := ⟨⟨i,ui,pi⟩,j,uj,pj⟩
    rcases hs_match_ambiguity w two three uv pq (hs_match_tables kc lc hit) with eq|⟨rs,mul⟩
    · exact (stable r s uv.1 eq).mp yes
    rcases sight_exchange w ab prod rs mul with ⟨ar,bs⟩|⟨br,as'⟩
    · exact (stable b s yx.1 bs).mp (abtest.mp ((stable a r xy.1 ar).mpr yes))
    exact (stable a s xy.1 as').mp (abtest.mpr ((stable b r yx.1 br).mpr yes))
  exact fun yes => ⟨p,q,s,pq,pi,pj,yes⟩

#print axioms ScalarFact
#print axioms SingleFact
#print axioms DoubleFact
#print axioms sight_exchange
#print axioms sight_double_fact
#print axioms sight_single_fact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
