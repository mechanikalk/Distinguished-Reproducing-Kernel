import RHUnits
import RHCenter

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

/-- Read a central scalar symmetry on both returned tables. Its adjoint
    must agree with the symmetry or with its additive opposite. -/
def Phase (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (x : X) : Prop :=
  hs_central K (am_mul Q e o x) ∧ hs_central L (am_mul Q e o x) ∧
  ∃ t, am_star Q e o x t ∧ (SameRow Q x t ∨ IntrinsicSum Q x t o)

/-- Finite nonempty sums of the preceding symmetries. No lattice, root
    of minus one, additive inverse or norm is specified in this closure. -/
def Generated (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (x : X) : Prop :=
  ∀ S : X → Prop, (∀ a, Phase Q e o K L a → S a) →
    (∀ a b c, S a → S b → IntrinsicSum Q a b c → S c) → S x

theorem phase_unit (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ a b z, K a b z ↔ ac_compact Q e o a b z)
    (l' : ∀ a b z, L a b z ↔ ac_partner Q e o a b z) :
    Phase Q e o K L x ↔ LatticeUnit Q e o i x := by
  constructor
  · rintro ⟨ck,cl,t,xt,h⟩
    have m := (unit_central_both w k' l' xt).mpr ⟨ck,cl⟩
    apply (four_units w hi x).mpr
    rcases h with eq|neg
    · rcases an_order_two w (am_move w m am_refl (am_rev eq) am_refl) with ex|ex
      · exact .inl ex
      exact .inr (.inl ex)
    obtain ⟨n,en,ii⟩ := hi
    have rx := ad_axis w m
    obtain ⟨p,xx,_⟩ := am_total w rx x
    have pe := ag_distrib w neg xx m (am_zero_right w rx)
    have pn := an_unique w (an_swap w pe) en
    exact .inr (.inr (rr_square_split w ii (am_move w xx am_refl am_refl pn)))
  intro unit
  obtain ⟨t,xt,m⟩ := unit_norm w hi unit
  obtain ⟨ck,cl⟩ := (unit_central_both w k' l' xt).mp m
  refine ⟨ck,cl,t,xt,?_⟩
  rcases (four_units w hi x).mp unit with ex|ex|ix|ix
  · exact .inl (am_star_congr w (am_star_move w am_star_one ex ex) xt am_refl)
  · exact .inl (am_star_congr w (an_self w ex) xt am_refl)
  · have it := am_star_move w xt (am_rev ix) am_refl
    exact .inr ((ag_rows w ix am_refl am_refl).mp (turn_star w hi it).1)
  obtain ⟨j,_,ij,_,_⟩ := am_star_total w (turn_axis w hi)
  have jx := an_unique w (turn_star w hi ij).1 ix
  have it := am_star_congr w (am_star_rev w ij) xt jx
  exact .inr ((ag_rows w am_refl it am_refl).mp (an_swap w ix))

/-- A set closed under addition and containing the phases contains the
    opposites of every generated point, including the zero sum. -/
theorem phase_lattice (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ a b z, K a b z ↔ ac_compact Q e o a b z)
    (l' : ∀ a b z, L a b z ↔ ac_partner Q e o a b z) (z : X) :
    Generated Q e o K L z ↔ Gaussian Q e o i z := by
  constructor
  · intro gen
    exact gen (Gaussian Q e o i) (fun _ h => ((phase_unit w hi k' l').mp h).1)
      (fun _ _ _ => gaussian_add w)
  intro hz S initial add
  let B (x : X) := S x ∧ ∀ y, IntrinsicSum Q x y o → S y
  have g := an_group w
  have basis {x : X} (h : LatticeUnit Q e o i x) : B x :=
    ⟨initial x ((phase_unit w hi k' l').mpr h),
      fun y xy => initial y ((phase_unit w hi k' l').mpr (unit_neg w h xy))⟩
  have sum : ∀ x y t, B x → B y → IntrinsicSum Q x y t → B t := by
    intro x y t hx hy xy
    refine ⟨add x y t hx.1 hy.1 xy,?_⟩
    intro c tc
    obtain ⟨u,xu,_⟩ := g.inverse x
    obtain ⟨v,yv,_⟩ := g.inverse y
    obtain ⟨d,uv⟩ := g.reversible.toProbeSum.total u v
    have dc := an_unique w (raq_neg_add w xu yv xy uv) tc
    exact add u v c (hx.2 u xu) (hy.2 v yv) ((ag_rows w am_refl am_refl dc).mp uv)
  have be := basis ((four_units w hi e).mpr (.inl am_refl))
  have bi := basis ((four_units w hi i).mpr (.inr (.inr (.inl am_refl))))
  obtain ⟨n,en,_⟩ := g.inverse e
  have bo := sum e n o be (basis ((four_units w hi n).mpr (.inr (.inl en)))) en
  have neg : ∀ x y, B x → IntrinsicSum Q x y o → B y := by
    intro x y hx xy
    refine ⟨hx.2 y xy,?_⟩
    intro a ya
    exact add x o a hx.1 bo.1 ((rc_add_zero w am_refl).mpr (an_unique w (an_swap w xy) ya))
  exact (gaussian_span w hz B bo be bi sum neg).1

#print axioms phase_unit
#print axioms phase_lattice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
