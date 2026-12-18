import RHZonalUnique
import RHZonalEnumeration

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


/-- Read the number of cells after removing one unit. The segment
    carries its own enumeration, with no prescribed size. -/
def ZGrid (Q : X → X → Prop) (e o n l : X) :=
  ∃ m I H d, BandSegment Q e o n m I H ∧
    H (fun _ => H (fun _ x => x = e)) d ∧ IntrinsicSum Q l e d

theorem zonal_grid_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) : ZGrid Q e o n l ↔ ZLabel Q e o n l := by
  have group := an_group w
  constructor
  · rintro ⟨m,I,H,d,seg,cells,ld⟩
    have nm := zonal_segment_size w pin hn seg
    obtain ⟨a,label⟩ := zlabel_total w hn
    obtain ⟨b,ab⟩ := group.reversible.toProbeSum.total a e
    have mm := zlabel_square w label nm ab
    have ra := am_star_axis w (rc_self w (zlabel_count w hn label))
    obtain ⟨t,bm,_⟩ := am_total w (an_sum_axis w ra am_unit ab) m
    have count := (band_counts w pin seg mm bm).1
    have db : SameRow Q d b := by
      refine index_single w seg.1 ?_ cells count
      intro _ _ _ _ first second
      refine index_single w seg.1 ?_ first second
      intro _ x y _ xe ye
      cases xe
      cases ye
      exact am_refl
    have la := pin (rw_exact pin ra) (rc_injective w ld ab db)
    subst l
    exact label
  intro label
  obtain ⟨m,nm⟩ := group.reversible.toProbeSum.total n e
  obtain ⟨I,H,seg⟩ := band_segment w pin hn nm
  obtain ⟨d,ld⟩ := group.reversible.toProbeSum.total l e
  have rl := am_star_axis w (rc_self w (zlabel_count w hn label))
  obtain ⟨t,dm,_⟩ := am_total w (an_sum_axis w rl am_unit ld) m
  exact ⟨m,I,H,d,seg,(band_counts w pin seg (zlabel_square w label nm ld) dm).1,ld⟩

/-- The grid and the degree constraint give identical spectral values.
    No label formula or grid size occurs in the statement. -/
theorem zonal_grid_degree (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hn : rc_count Q e o n) (rl : Aligned Q e l) (law : ZResponse Q e o K L l T) :
    ZGrid Q e o n l ↔ ZDegree Q e o n T :=
  (zonal_grid_iff w pin hn).trans (zresponse_degree w pin k' l' rl hn law).symm

/-- No selected enumeration, parameter, initial reading, coefficient
    relation or auxiliary product enters the left side of this comparison. -/
theorem zonal_grid_response (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hn : rc_count Q e o n) :
    ∃ l, ZGrid Q e o n l ∧ ZLabel Q e o n l ∧
      ZResponse Q e o K L l (ZCoeff Q e o l) ∧ ZDegree Q e o n (ZCoeff Q e o l) ∧
      (∀ m, ZGrid Q e o n m → m = l) ∧
      ∀ m A, Aligned Q e m → ZResponse Q e o K L m A → ZDegree Q e o n A →
        m = l ∧ ∀ j a, A j a ↔ ZCoeff Q e o l j a := by
  obtain ⟨l,label⟩ := zlabel_total w hn
  have rl := am_star_axis w (rc_self w (zlabel_count w hn label))
  have grid := zonal_grid_iff (l:=l) w pin hn
  refine ⟨l,grid.mpr label,label,zcoeff_response w pin k' l' rl,
    (zdegree_iff w pin rl hn).mpr label,
    fun _ g => zlabel_unique w pin hn ((zonal_grid_iff w pin hn).mp g) label,?_⟩
  intro m A rm law degree
  have eq := zlabel_unique w pin hn ((zresponse_degree w pin k' l' rm hn law).mp degree) label
  subst m
  exact ⟨rfl,zresponse_unique w pin k' l' rm law⟩

#print axioms ZGrid
#print axioms zonal_grid_iff
#print axioms zonal_grid_degree
#print axioms zonal_grid_response
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
