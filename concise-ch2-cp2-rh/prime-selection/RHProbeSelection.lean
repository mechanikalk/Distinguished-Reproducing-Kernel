import RHPolarSelection
import RHProbeAreas

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {A B C E G H I J N U V W Y Z : X}

/-- The two readings exist and are independent of frames and names.
    On the basis, satisfying the simultaneous tests is equivalent to
    being that pair of readings. Signed areas then recover every output,
    even for candidates with no assumed linearity. -/
theorem probe_selection (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∃ b, PlaneFrame Q e o e e b) ∧
      (∀ d p u h, Aligned Q e d → Aligned Q e p → Aligned Q e u → Aligned Q e h →
        ∃ Y J, Aligned Q e Y ∧ Aligned Q e J ∧ ∀ b, PlaneFrame Q e o e e b → ∀ y j,
          (PrimeProbe Q e o K L b d p u h y ∧ PrimeProbe Q e o K L b d o u h j ↔
            SameRow Q y Y ∧ SameRow Q j J)) ∧
      ∀ d p, Aligned Q e d → Aligned Q e p → ¬ SameRow Q p o →
        ∃ z n t, am_mul Q e o d d z ∧ NormAt Q e o p n ∧ IntrinsicSum Q z n t ∧
          (∀ y j v g,
            (ColumnTests Q e o K L z n y j v g ↔
              SameRow Q y t ∧ SameRow Q j z ∧ SameRow Q v e ∧ SameRow Q g e) ∧
            ∀ b, PlaneFrame Q e o e e b →
              ((PrimeProbe Q e o K L b d p e o y ∧ PrimeProbe Q e o K L b d o e o j ∧
               PrimeProbe Q e o K L b d p o e v ∧ PrimeProbe Q e o K L b d o o e g) ↔
                ColumnTests Q e o K L z n y j v g)) ∧
          ∀ b, PlaneFrame Q e o e e b → ∀ u h y j, Aligned Q e u → Aligned Q e h →
            (PrimeProbe Q e o K L b d p u h y ∧ PrimeProbe Q e o K L b d o u h j ↔
              ∃ x k v g U H, ColumnTests Q e o K L z n x k v g ∧
                am_mul Q e o n u U ∧ am_mul Q e o n h H ∧
                Area Q e o y j v g U ∧ Area Q e o x k y j H)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨b,fr,_⟩ := frame_complete w (ap_scalar w am_unit) (am_one_live w)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  refine ⟨⟨b,fr⟩,?_,?_⟩
  · intro d p u h rd rp ru rh
    obtain ⟨Y,rY,left⟩ := prime_probe_select w k' l' rd rp ru rh
    obtain ⟨J,rJ,right⟩ := prime_probe_select w k' l' rd (am_null w) ru rh
    refine ⟨Y,J,rY,rJ,?_⟩
    intro c fc y j
    exact ⟨fun ⟨a,b⟩ => ⟨(left c fc y).mp a,(right c fc j).mp b⟩,
      fun ⟨a,b⟩ => ⟨(left c fc y).mpr a,(right c fc j).mpr b⟩⟩
  intro d p rd rp np
  obtain ⟨z,dd,_⟩ := am_total w rd d
  obtain ⟨n,pn⟩ := scalar_norm w rp
  have live := fun h => np ((norm_zero w pn).mp h)
  have rz := am_closed w dd rd
  obtain ⟨t,_,zn,_⟩ := ah_sum w rz (norm_pair_axis w pn).1
  have tests := fun {x k v g : X} =>
    column_tests_iff (y:=x) (j:=k) (v:=v) (g:=g) w k' l' rz pn live zn
  refine ⟨z,n,t,dd,pn,zn,?_,?_⟩
  · intro y j v g
    exact ⟨tests,fun _ fc => probe_columns_iff w k' l' fc dd pn live⟩
  intro c fc u h y j ru rh
  constructor
  · intro read
    have basis := (tests (x:=t) (k:=z) (v:=e) (g:=e)).mpr ⟨am_refl,am_refl,am_refl,am_refl⟩
    obtain ⟨U,H,areas⟩ := (probe_area_iff w k' l' fc dd pn live basis ru rh).mp read
    exact ⟨t,z,e,e,U,H,basis,areas⟩
  rintro ⟨x,k,v,g,U,H,basis,areas⟩
  exact (probe_area_iff w k' l' fc dd pn live basis ru rh).mpr ⟨U,H,areas⟩

#print axioms probe_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
