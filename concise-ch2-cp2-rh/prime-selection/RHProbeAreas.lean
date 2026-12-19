import RHProbeColumns
import RHSignedMinor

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

/-- The images of the basis determine every output by measurements
    of signed area against those images. No linearity is assumed. -/
theorem probe_area_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (fr : PlaneFrame Q e o e e b) (dd : am_mul Q e o d d z)
    (pn : NormAt Q e o p n) (live : ¬ SameRow Q n o)
    (basis : ColumnTests Q e o K L z n x k v g)
    (ru : Aligned Q e u) (rh : Aligned Q e h) :
    (PrimeProbe Q e o K L b d p u h y ∧ PrimeProbe Q e o K L b d o u h j) ↔
      ∃ U H, am_mul Q e o n u U ∧ am_mul Q e o n h H ∧
        Area Q e o y j v g U ∧ Area Q e o x k y j H := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have rz := am_closed w dd (ad_axis w dd)
  have rn := (norm_pair_axis w pn).1
  obtain ⟨t,rt,zn,_⟩ := ah_sum w rz rn
  obtain ⟨xt,kz,ve,ge⟩ := (column_tests_iff w k' l' rz pn live zn).mp basis
  obtain ⟨U,nu,_⟩ := am_total w rn u
  obtain ⟨H,nh,_⟩ := am_total w rn h
  obtain ⟨a,zu,_⟩ := am_total w rz u
  obtain ⟨r,tu,_⟩ := am_total w rt u
  -- Compare any proposed y,j with the actual readings Y,J.
  obtain ⟨J,_,aj,_⟩ := ah_sum w (am_closed w zu ru) rh
  obtain ⟨Y,_,ry,_⟩ := ah_sum w (am_closed w tu ru) rh
  have left := prime_probe_value (v:=y) w k' l' fr dd pn zn (aq_comm w tu ru) rh ry
  have right := prime_probe_value (v:=j) w k' l' fr dd
    (show NormAt Q e o o o from ⟨o,am_star_zero,am_zero_left⟩)
    (zero z).2 (aq_comm w zu ru) rh aj
  have add : IntrinsicSum Q J U Y :=
    defect_assoc w (an_swap w aj) (ad_right w grp zn zu nu tu) (an_swap w ry)
  obtain ⟨A,na,_⟩ := am_total w rn a
  obtain ⟨B,nJ,_⟩ := am_total w rn J
  obtain ⟨C,zj,_⟩ := am_total w rz j
  obtain ⟨E,nj,_⟩ := am_total w rn j
  obtain ⟨I,tj,_⟩ := am_total w rt j
  obtain ⟨V,zy,_⟩ := am_total w rz y
  have zU := packet_commute w nu zu na
  have ab := ag_distrib w aj na nh nJ
  have ce := ad_right w grp zn zj nj tj
  have xj := am_move w tj (am_rev xt) am_refl am_refl
  constructor
  · rintro ⟨one,two⟩
    have out := left.mp one
    have low := right.mp two
    have plus := (ag_rows w low am_refl out).mpr add
    have axis := an_sum_axis w (am_closed w tu ru) rh ((ag_rows w am_refl am_refl out).mpr ry)
    have yk := am_move w (aq_comm w zy axis) am_refl (am_rev kz) am_refl
    have ea := (am_cancel w live nj nJ).mp low
    have cb := (ag_rows w am_refl ea am_refl).mp ce
    exact ⟨U,H,nu,nh,
      ⟨y,j,am_move w (am_one_right w axis) am_refl (am_rev ge) am_refl,
        am_move w am_one_left (am_rev ve) am_refl am_refl,plus⟩,
      ⟨I,V,xj,yk,defect_assoc w (ag_distrib w plus zj zU zy) ab cb⟩⟩
  rintro ⟨_,_,nu',nh',⟨_,_,yg,vj,first⟩,⟨_,_,xj',yk,second⟩⟩
  have axis := ad_axis w yg
  have plus := (ag_rows w (am_congr w vj am_one_left ve am_refl)
    (am_congr w nu' nu am_refl am_refl) (am_congr w yg (am_one_right w axis) am_refl ge)).mp first
  have last := (ag_rows w (am_congr w yk (aq_comm w zy axis) am_refl kz)
    (am_congr w nh' nh am_refl am_refl) (am_congr w xj' xj am_refl am_refl)).mp second
  -- The two signed areas give z*j + n*J = (z+n)*j. Cancel z*j, then n.
  have cb := az_rotate w (ag_distrib w plus zj zU zy) ab last
  have low := (am_cancel w live nj nJ).mpr (grp.cancel ce cb am_refl)
  exact ⟨left.mpr (grp.single ((ag_rows w low am_refl am_refl).mp plus) add),right.mpr low⟩

#print axioms probe_area_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
