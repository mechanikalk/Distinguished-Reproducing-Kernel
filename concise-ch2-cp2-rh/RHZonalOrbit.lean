import RHZonalTransport
import RHZonalRestart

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- Marks are related by a symmetry. Every matching symmetry carries
    the three slots of the tables and of the series together. -/
def ZonalOrbit (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  ∀ i U V, hs_shared Q i U V →
    (∃ H, Bridge Q Q H ∧ H e i) ∧
    ∀ H, Bridge Q Q H → H e i → H o o ∧
      ∀ x y z a b c, H x a → H y b → H z c →
        (K x y z ↔ U a b c) ∧ (L x y z ↔ V a b c) ∧
        (ap_value Q e o x y z ↔ ap_value Q i o a b c) ∧
        (rc_count Q e o x ↔ rc_count Q i o a) ∧
        (Within Q e o x y ↔ Within Q i o a b) ∧
        (ZLabel Q e o x y ↔ ZLabel Q i o a b) ∧
        (ZCoeff Q e o x y z ↔ ZCoeff Q i o a b c) ∧
        ∀ r s u v, H r u → H s v → (ZStep Q e o x y z r s ↔ ZStep Q i o a b c u v)

theorem zonal_orbit (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ZonalOrbit Q e o K L := by
  intro i U V shared
  obtain ⟨sol,pin'⟩ := hs_shared_recover shared
  have level := (un_mark_norm w).mp (un_support.mpr ⟨U,V,sol⟩)
  refine ⟨un_orbit w level,?_⟩
  intro H d ei
  obtain ⟨u,ou⟩ := d.left o
  have eq := pin (rw_exact pin (am_null w)) ((am_is_zero w).mp ((d.origin ou).mp (ra_origin w)))
  subst u
  obtain ⟨p,_,_,_,_,w',u',v'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have eq' := pin (rw_exact pin (am_null w)) ((am_is_zero w).mp (ra_origin w'))
  subst p
  refine ⟨ou,?_⟩
  intro x y z a b c xa yb zc
  exact ⟨(k' _ _ _).trans ((un_compact d ei ou xa yb zc).trans (u' _ _ _).symm),
    (l' _ _ _).trans ((un_partner d ei ou xa yb zc).trans (v' _ _ _).symm),
    un_value d ei ou xa yb zc,zcount_carry d ei ou xa,zwithin_carry d ei ou xa yb,
    zlabel_carry d ei ou xa yb,zcoeff_carry d ei ou (ra_origin w) pin pin' xa yb zc,
    fun _ _ _ _ => zstep_carry d ei ou xa yb zc⟩

/-- Only one table is named. The second face and the comparison
    across all separated marks are recovered, with no spectral input. -/
def ZonalObject (Q : X → X → Prop) (e o f : X) (K : X → X → X → Prop) :=
  hs_shared Q e K (hs_dual K) ∧ Origin Q o ∧ ZonalRestart Q e o K ∧
    ZonalOrbit Q e o K (hs_dual K) ∧ ZonalGeometry Q e o f ∧ ZonalBands Q e o K (hs_dual K)

theorem zonal_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f K, hs_member K (hs_dual K) (ZonalObject Q e o f K) := by
  obtain ⟨e,K,L,base,pin⟩ := hs_exact_criterion.mp h
  have sol : rax_solution Q e K (hs_dual K) :=
    hs_replace_tables base (fun _ _ _ => Iff.rfl) (hs_group_duality base).1
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact ⟨e,o,f,K,(hs_member_rule sol _).mp
    ⟨hs_at_pair sol pin,ra_origin w,zonal_restart sol pin w k' l',zonal_orbit w pin k' l',
      zonal_geometry w pin,zonal_bands w pin k' l'⟩⟩

theorem zonal_iff :
    Concise.ContactInput.datum Q ↔ ∃ e o f K, hs_member K (hs_dual K) (ZonalObject Q e o f K) := by
  refine ⟨zonal_from_datum,?_⟩
  rintro ⟨e,_,_,K,stored⟩
  exact hs_exact_criterion.mpr ⟨e,K,hs_dual K,hs_shared_recover (hs_member_read stored).1⟩

#print axioms ZonalOrbit
#print axioms zonal_orbit
#print axioms ZonalObject
#print axioms zonal_from_datum
#print axioms zonal_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
