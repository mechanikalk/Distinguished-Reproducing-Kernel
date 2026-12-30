import ParticleSquareEven

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Comparing opposite inputs removes the linear term. At the unit and
    a quarter-turn the remaining squares have opposite signs, forcing
    the slope to vanish. The unit reading then fixes the linear term. -/
theorem particle_square_slope (w : rw_marked Q e o f M D₀ P)
    (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (test : ∀ s, Aligned Q e s → (¬ SameRow Q s o) → ∃ u v h y,
      am_mul Q e o s c u ∧ am_mul Q e o s d v ∧ IntrinsicSum Q b v h ∧
      am_mul Q e o h h y ∧ IntrinsicSum Q u y C) :
    SameRow Q c o ∧ SameRow Q d o := by
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨B,bb,_⟩ := am_total w rb b
  obtain ⟨D,dd,_⟩ := am_total w rd d
  have even {s a p : X} (ns : ¬ SameRow Q s o)
      (ss : am_mul Q e o s s a) (aD : am_mul Q e o a D p) :
      IntrinsicSum Q B p C := by
    have rs := ad_axis w ss
    obtain ⟨t,st,ts⟩ := law.inverse s
    have rt := az_diff_axis w rs (am_null w) st
    have nt : ¬ SameRow Q t o := fun to' => ns ((rc_add_zero w to').mp st)
    obtain ⟨u,v,h,y,sc,sd,bv,hh,uy⟩ := test s rs ns
    obtain ⟨m,k,l,z,tc,td,bk,ll,mz⟩ := test t rt nt
    have mu := ag_distrib w ts (aq_comm w tc rc) (aq_comm w sc rc) (am_zero_right w rc)
    have vk := ad_right w law st sd td am_zero_left
    have Cm := an_swap w (az_rotate w mu uy (zero y).1)
    have Cu := an_swap w (az_rotate w (an_swap w mu) mz (zero z).1)
    exact particle_square_even w vk bv bk mu Cm Cu hh ll bb (aq_quad w ss dd sd sd aD)
  obtain ⟨i,n,en,ii⟩ := turn_exists w
  have ni : ¬ SameRow Q i o := fun io => (an_axis w en).2 ((am_zero w ii).mpr (.inl io))
  obtain ⟨N,neg,_⟩ := law.inverse D
  have pos := even (am_one_live w) am_one_left am_one_left
  have opp := even ni ii ((an_left w en).mpr neg)
  have Dz := (an_fixed w neg).mp (law.cancel pos opp am_refl)
  have dz := ((am_zero w dd).mp Dz).elim (fun h => h) (fun h => h)
  obtain ⟨u,v,h,y,ec,ed,bv,hh,uy⟩ := test e am_unit (am_one_live w)
  have bh := (rc_add_zero w ((am_zero w ed).mpr (.inr dz))).mp bv
  have yC := am_trans (am_congr w hh bb (am_rev bh) (am_rev bh)) ((rc_add_zero w Dz).mp pos)
  have uz := law.cancel (an_swap w uy) ((rc_add_zero w am_refl).mpr yC) am_refl
  exact ⟨((am_zero w ec).mp uz).resolve_left (am_one_live w),dz⟩

#print axioms particle_square_slope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
