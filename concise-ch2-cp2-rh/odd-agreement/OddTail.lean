import AgreementStep
import RHCommutator

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {g h U H V G A B C D I J K L R T W Y Z : X}

/-- At n + (e + z) = o, a single step has u + x = h and d u + x = j,
    with d = e + z. No restriction on the factorization of the mark. -/
theorem odd_single (w : rw_marked Q e o f M D₀ P)
    (ez : IntrinsicSum Q e z d) (nd : IntrinsicSum Q n d o)
    (step : NormStep Q e o z n u h x j) :
    IntrinsicSum Q u x h ∧ ∃ a, am_mul Q e o d u a ∧ IntrinsicSum Q a x j := by
  obtain ⟨_,_,zu,hj,nu,nx⟩ := step
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero group.origin
  obtain ⟨a,du,_⟩ := am_total w (an_sum_axis w am_unit (ad_axis w zu) ez) u
  have ua := ad_right w group ez am_one_left zu du
  have na := ad_right w group nd nu du am_zero_left
  have ax := az_rotate w (an_swap w na) nx (zero j).1
  obtain ⟨r,ux⟩ := group.reversible.toProbeSum.total u x
  have rh := group.cancel (az_rotate w (an_swap w ua) ux ax) (an_swap w hj) am_refl
  exact ⟨(ag_rows w am_refl am_refl rh).mp ux,a,du,ax⟩

/-- Two applications scale both coordinates by d, the negative norm. -/
theorem odd_double (w : rw_marked Q e o f M D₀ P)
    (ez : IntrinsicSum Q e z d) (nd : IntrinsicSum Q n d o)
    (one : NormStep Q e o z n u h x j) (two : NormStep Q e o z n x j p q) :
    am_mul Q e o d u p ∧ am_mul Q e o d h q := by
  obtain ⟨ux,_,du,ax⟩ := odd_single w ez nd one
  obtain ⟨xp,_,dx,bp⟩ := odd_single w ez nd two
  have dp := am_move w du am_refl am_refl ((an_group w).cancel (an_swap w ax) xp am_refl)
  obtain ⟨_,dh,_⟩ := am_total w (ad_axis w du) h
  exact ⟨dp,am_move w dh am_refl am_refl
    ((an_group w).single (ag_distrib w ux dp dx dh) (an_swap w bp))⟩

/-- The comparison rows have the form u = v + t, h + z v = t,
    second flux zero. This shape is derived from the four-step swap. -/
def SwapShape (Q : X → X → Prop) (e o z u h v t : X) : Prop :=
  IntrinsicSum Q v t u ∧ ∃ a, am_mul Q e o z v a ∧ IntrinsicSum Q h a t

/-- Append one norm. The new trace gap is the old one multiplied
    by n + (e + z). -/
theorem odd_first (w : rw_marked Q e o f M D₀ P)
    (ez : IntrinsicSum Q e z d) (nb : IntrinsicSum Q n d b)
    (shape : SwapShape Q e o z u h v t)
    (one : NormStep Q e o z n u h x j) (two : NormStep Q e o z n v o y k) :
    IntrinsicSum Q x k y ↔ SameRow Q b o ∨ SameRow Q t o := by
  obtain ⟨vt,_,zv,ha⟩ := shape
  obtain ⟨_,_,zu,hj,nu,nx⟩ := one
  obtain ⟨_,_,_,_,nv,ny⟩ := two
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero group.origin
  obtain ⟨_,zt,_⟩ := am_total w (ad_axis w zu) t
  have tj := defect_assoc w ha (ag_distrib w vt zv zt zu) hj
  obtain ⟨_,dt,_⟩ := am_total w (an_sum_axis w am_unit (ad_axis w zu) ez) t
  have dj := am_move w dt am_refl am_refl
    (group.single (ad_right w group ez am_one_left zt dt) tj)
  obtain ⟨_,nt,_⟩ := am_total w (ad_axis w nu) t
  obtain ⟨_,bt,_⟩ := am_total w (an_sum_axis w (ad_axis w nu) (ad_axis w dt) nb) t
  have dx := az_rotate w (ag_distrib w vt nv nt nu) (ad_right w group nb nt dj bt) nx
  constructor
  · intro ok
    have eq := group.cancel (an_swap w ok) (an_swap w ny) am_refl
    exact (am_zero w bt).mp (group.cancel dx (zero _).2 eq)
  · intro vanish
    exact (ag_rows w (am_rev ((rc_add_zero w ((am_zero w bt).mpr vanish)).mp dx))
      am_refl am_refl).mp ny

/-- All comparisons after an odd number of further applications of n.
    The seeds are one actual step on both gap columns. The extension
    rule appends two more steps, retaining both intermediate readings. -/
def OddRun (Q : X → X → Prop) (e o z n u h v p q r s : X) : Prop :=
  ∀ C : X → X → X → X → Prop,
    (∀ x j y k, NormStep Q e o z n u h x j → NormStep Q e o z n v o y k → C x j y k) →
    (∀ a b c d x j y k l m t i, C a b c d →
      NormStep Q e o z n a b x j → NormStep Q e o z n c d y k →
      NormStep Q e o z n x j l m → NormStep Q e o z n y k t i → C l m t i) →
    C p q r s

def OddTies (Q : X → X → Prop) (e o z n u h v : X) : Prop :=
  ∀ p q r s, OddRun Q e o z n u h v p q r s → IntrinsicSum Q p s r

/-- The unbounded conjunction on this swap at a nonvanishing initial
    gap is equivalent to a single scalar equation. -/
theorem odd_criterion (w : rw_marked Q e o f M D₀ P)
    (rn : Aligned Q e n) (ez : IntrinsicSum Q e z d)
    (shape : SwapShape Q e o z u h v t) (live : ¬ SameRow Q t o) :
    OddTies Q e o z n u h v ↔ IntrinsicSum Q n d o := by
  obtain ⟨_,zv,_⟩ := id shape.2
  have rz := ad_axis w zv
  constructor
  · intro all
    obtain ⟨_,_,one⟩ := norm_step_total w rz rn u h
    obtain ⟨_,_,two⟩ := norm_step_total w rz rn v o
    obtain ⟨b,nb⟩ := (an_group w).reversible.toProbeSum.total n d
    have same := all _ _ _ _ (fun _ start _ => start _ _ _ _ one two)
    have bo := ((odd_first w ez nb shape one two).mp same).resolve_right live
    exact (ag_rows w am_refl am_refl bo).mp nb
  · intro nd p q r s run
    refine run (fun a _ c d' => IntrinsicSum Q a d' c) ?_ ?_
    · exact fun _ _ _ _ one two => (odd_first w ez nd shape one two).mpr (.inl am_refl)
    intro a b c g x j y k l m t' i old one two three four
    obtain ⟨dl,_⟩ := odd_double w ez nd one three
    obtain ⟨dt,di⟩ := odd_double w ez nd two four
    exact ag_distrib w old dl di dt

#print axioms odd_single
#print axioms odd_double
#print axioms SwapShape
#print axioms odd_first
#print axioms OddRun
#print axioms OddTies
#print axioms odd_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
