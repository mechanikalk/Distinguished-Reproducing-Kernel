import ParticleSector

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

/-- Any label is a scalar displacement of the moved unit.
    The common action exists also for a blank label. -/
theorem particle_label_orbit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x : X) :
    ∃ R' s u, TableAction K R' ∧ TableAction L R' ∧ R' e u ∧ am_mul Q e o s u x := by
  obtain ⟨_,xx,_⟩ := ap_total w x x
  obtain ⟨a,star,aa⟩ := ro_diag w xx
  have an := norm_pair_axis w (p:=a) ⟨a,star,aa⟩
  obtain ⟨R',kr,lr,ax⟩ := (shell_orbit w kc lp an).2.1.mp xx
  obtain ⟨u,eu⟩ := kr.total e
  exact ⟨R',a,u,kr,lr,eu,(hs_action_linear w kc lp kr).2.2.2 eu ax (am_one_right w (ad_axis w aa))⟩

/-- At every admitted unit, every unit phase is realized by a
    joint symmetry acting on just the second coordinate. -/
theorem particle_transverse (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (unit : NormAt Q e o i e) :
    ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e e ∧
      ∀ x z a b c, R' x z → FramePoint Q e o f x a b → am_mul Q e o i b c →
        FramePoint Q e o f z a c := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have basis : PlaneFrame Q e o e e f :=
    ⟨am_one_live w,ap_scalar w am_unit,(ap_coordinates w (zero f).1 am_one_left (am_null w)).2,
      (ap_coordinates w (zero e).2 am_zero_left am_unit).2⟩
  obtain ⟨R',⟨kr,re,y,fy,iy⟩,lr,_⟩ := fix_realize w kc lp basis unit
  obtain ⟨_,_,add,mul⟩ := hs_action_linear w kc lp kr
  refine ⟨R',kr,lr,re,?_⟩
  rintro x z a b c xz ⟨ra,rb,t,bf,at'⟩ ib
  obtain ⟨A,aa⟩ := kr.total a
  obtain ⟨T,tt⟩ := kr.total t
  have eq := am_congr w (mul re aa (am_one_right w ra)) (am_one_right w ra) am_refl am_refl
  exact ⟨ra,am_closed w ib rb,T,am_compose w (aq_comm w ib rb) iy (mul fy tt bf),
    (ag_rows w eq am_refl am_refl).mp (add aa tt xz at')⟩

/-- Move a live reading to the unit without any assertion that
    an arbitrary point itself has unit length. -/
theorem particle_at_unit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (space : SharedSpace Q e o K L 𝒮) (mem : 𝒮 F') (power : SectionPower Q e o F' j)
    (hit : F' x z) (nz : ¬ SameRow Q z o) :
    ∃ G' a, 𝒮 G' ∧ G' e a ∧ ¬ SameRow Q a o := by
  obtain ⟨_,s,u,kr,lr,eu,su⟩ := particle_label_orbit w kc lp x
  obtain ⟨a,ua⟩ := (particle_span w kc two three (space.1 _ mem) u).1
  obtain ⟨_,b,_,va,xb⟩ := power s u x a su ua
  obtain ⟨G',gg,move⟩ := particle_space_pull space kr lr mem
  refine ⟨G',a,gg,(move e u a eu).mpr ua,?_⟩
  intro ao
  exact nz (am_trans (particle_section_single w kc two three (space.1 _ mem) hit xb)
    ((am_zero w va).mpr (.inr ao)))

#print axioms particle_label_orbit
#print axioms particle_transverse
#print axioms particle_at_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
