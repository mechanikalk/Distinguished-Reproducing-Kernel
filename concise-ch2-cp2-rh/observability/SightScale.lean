import RHProbe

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

#print axioms PredictsCell
#print axioms sight_scale
#print axioms SameCell
#print axioms sight_cell
#print axioms sight_two
#print axioms sight_half
#print axioms sight_no_rule
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
