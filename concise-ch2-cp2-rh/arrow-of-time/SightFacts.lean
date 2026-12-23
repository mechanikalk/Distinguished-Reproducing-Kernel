import ArrowGeometry

/-! Scalar propositions at one and two scales. Proofs from 9fc26aff1. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

-- RHProbe.lean
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}

/-- Read both faces at a pair and again after adding the first point
    to itself. All input names are existential. Only the four returned
    entries and their candidate pairing remain visible. -/
def DoubleProbe (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (k l m n a : X) : Prop :=
  ∃ x y u, IntrinsicSum Q x x u ∧ K x y k ∧ L x y l ∧
    K u y m ∧ L u y n ∧ ap_value Q e o x y a

/-- A disagreement at both probes would require the product of the
    two competing pairing values to be three both before and after
    doubling. That would make the square of two equal to one. -/
theorem probe_match (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ha : DoubleProbe Q e o K L k l m n a)
    (hb : DoubleProbe Q e o K L k l m n b) : SameRow Q a b := by
  obtain ⟨x,y,u,xx,kx,lx,ku,lu,xy⟩ := ha
  obtain ⟨s,r,v,ss,ks,ls,kv,lv,sr⟩ := hb
  have hit : hs_match K L x y s r := ⟨⟨k,kx,ks⟩,l,lx,ls⟩
  have again : hs_match K L u y v r := ⟨⟨m,ku,kv⟩,n,lu,lv⟩
  exact ap_unique w (hs_match_twice w xy xx ss (hs_match_tables k' l' hit)
    (hs_match_tables k' l' again)) sr

end

-- observability/SightScale.lean
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}

/-- A change of the first argument admits prediction if the old two labels
    suffice to specify the entire new cell, for every realization of those labels.
    A relation is allowed, without a choice of canonical output names. -/
def PredictsCell (K L : X → X → X → Prop) (step : X → X → Prop) : Prop :=
  ∃ B : X → X → X → X → Prop, ∀ x y p k l, step x p → K x y k → L x y l →
    ∀ m n, B k l m n ↔ K p y m ∧ L p y n

/-- Doubling is total in both directions and a bijection up to equality
    of rows, even for points off the scalar axis. -/
theorem sight_scale (w : rw_marked Q e o f M D P) :
    (∀ x, ∃ p, IntrinsicSum Q x x p) ∧ (∀ p, ∃ x, IntrinsicSum Q x x p) ∧
    ∀ x u p q, IntrinsicSum Q x x p → IntrinsicSum Q u u q →
      (SameRow Q x u ↔ SameRow Q p q) := by
  obtain ⟨t,rt,two,_⟩ := ah_sum w am_unit am_unit
  have nz := ri_two_live w two
  refine ⟨fun x => (an_group w).reversible.toProbeSum.total x x,?_,
    fun _ _ _ _ xp uq => am_cancel w nz ((ri_double w two).mpr xp) ((ri_double w two).mpr uq)⟩
  intro p
  obtain ⟨h,rh,_,_,th,_⟩ := am_inverse w rt nz
  obtain ⟨x,hp,_⟩ := am_total w rh p
  obtain ⟨_,tx,_⟩ := am_total w rt x
  have back := am_congr w (am_compose w th hp tx) am_one_left am_refl am_refl
  exact ⟨x,(ri_double w two).mp (am_move w tx am_refl am_refl back)⟩

/-- Equality of the two sets of output names, with no chosen representatives. -/
def SameCell (K L : X → X → X → Prop) (x y u v : X) : Prop :=
  (∀ k, K x y k ↔ K u v k) ∧ (∀ l, L x y l ↔ L u v l)

variable (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
include w kc lc

/-- A common output on each face already means equality of the full cells.
    This includes the partner's blank and repeated names for the same row. -/
theorem sight_cell : hs_match K L x y u v ↔ SameCell K L x y u v := by
  have carry {i j a b k l : X} (ik : K i j k) (il : L i j l)
      (ak : K a b k) (al : L a b l) :
      (∀ t, K i j t → K a b t) ∧ (∀ t, L i j t → L a b t) := by
    constructor
    · intro t it
      have eq := ac_compact_unique w ((kc _ _ _).mp ik) ((kc _ _ _).mp it)
      obtain ⟨z,az,sk⟩ := (kc _ _ _).mp ak
      exact (kc _ _ _).mpr ⟨z,az,hs_shift_move w sk am_refl eq⟩
    intro t it
    have eq := ac_partner_unique w ((lc _ _ _).mp il) ((lc _ _ _).mp it)
    obtain ⟨z,g,h,az,neg,sh,r⟩ := (lc _ _ _).mp al
    refine (lc _ _ _).mpr ⟨z,g,h,az,neg,sh,?_⟩
    rcases r with ⟨ho,lo⟩ | inv
    · exact .inl ⟨ho,am_trans (am_rev eq) lo⟩
    exact .inr (am_move w inv am_refl eq am_refl)
  constructor
  · rintro ⟨⟨_,xk,uk⟩,_,xl,ul⟩
    have a := carry xk xl uk ul
    have b := carry uk ul xk xl
    exact ⟨fun t => ⟨a.1 t,b.1 t⟩,fun t => ⟨a.2 t,b.2 t⟩⟩
  exact fun eq => hs_match_of_cells w kc lc (fun r => (eq.1 r).mp) (fun s => (eq.2 s).mp)

/-- Two scales capture exactly the pairing row. They need not recover the
    two input points separately. -/
theorem sight_two (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v b)
    (xp : IntrinsicSum Q x x p) (uq : IntrinsicSum Q u u q) :
    SameRow Q a b ↔ SameCell K L x y u v ∧ SameCell K L p y q v := by
  constructor
  · intro eq
    have ub := ap_compat w uv am_refl am_refl (am_rev eq)
    obtain ⟨_,aa⟩ := (an_group w).reversible.toProbeSum.total a a
    exact ⟨(sight_cell w kc lc).mp (hs_value_cells w kc lc xy ub),
      (sight_cell w kc lc).mp (hs_value_cells w kc lc
        (ap_add w xy xy xp aa) (ap_add w ub ub uq aa))⟩
  rintro ⟨first,second⟩
  exact ap_unique w (hs_match_twice w xy xp uq
    (hs_match_tables kc lc ((sight_cell w kc lc).mpr first))
    (hs_match_tables kc lc ((sight_cell w kc lc).mpr second))) uv

/-- The collision at the middle scale cannot occur at either adjacent
    scale. This direction goes from a shared half-scale report to the
    original pairing via linearity. -/
theorem sight_half (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v b)
    (hx : IntrinsicSum Q p p x) (hu : IntrinsicSum Q q q u)
    (now : SameCell K L x y u v) (prev : SameCell K L p y q v) : SameRow Q a b := by
  obtain ⟨c,cy,_⟩ := ap_total w p y
  obtain ⟨d,dv,_⟩ := ap_total w q v
  have cd := (sight_two w kc lc cy dv hx hu).mpr ⟨prev,now⟩
  obtain ⟨_,cc⟩ := (an_group w).reversible.toProbeSum.total c c
  have dd := (ag_rows w cd cd am_refl).mp cc
  exact am_trans (ap_unique w xy (ap_add w cy cy hx cc))
    (ap_unique w (ap_add w dv dv hu dd) uv)

/-- Refute even a relational predictor by a single distinguishing test. -/
theorem sight_no_rule {step : X → X → Prop} (xp : step x p) (uq : step u q)
    (now : SameCell K L x y u v) (diff : ¬ SameCell K L p y q v) :
    ¬ PredictsCell K L step := by
  rintro ⟨B,rule⟩
  obtain ⟨⟨k,xk,uk⟩,l,xl,ul⟩ := (sight_cell w kc lc).mpr now
  obtain ⟨⟨m,km,_⟩,n,ln,_⟩ := ac_total w p y
  have pm := (kc _ _ _).mpr km
  have pn := (lc _ _ _).mpr ln
  have next := (rule u v q k l uq uk ul m n).mp ((rule x y p k l xp xk xl m n).mpr ⟨pm,pn⟩)
  exact diff ((sight_cell w kc lc).mp ⟨⟨m,pm,next.1⟩,n,pn,next.2⟩)

end

-- observability/SightFacts.lean
section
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

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
