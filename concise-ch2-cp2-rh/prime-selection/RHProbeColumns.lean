import RHPrimeProbe
import RHWronskian
import RHAxisGap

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

/-- For columns (y,j), (v,g), the unit test, area and just the gain
    on input (1,0). Both pairings are decoded from the two tables. -/
def ColumnTests (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (z n y j v g : X) : Prop :=
  SameRow Q v e ∧ SameRow Q g e ∧ Area Q e o y j v g n ∧
    ∃ a c i, hs_decode Q e K L j j a ∧ hs_decode Q e K L j y c ∧
      am_mul Q e o n z i ∧ IntrinsicSum Q a i c

/-- The three tests determine the entire matrix. No recurrence theorem
    or propagation of energy is used in either direction. -/
theorem column_tests_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (pn : NormAt Q e o p n) (live : ¬ SameRow Q n o)
    (zn : IntrinsicSum Q z n t) :
    ColumnTests Q e o K L z n y j v g ↔
      SameRow Q y t ∧ SameRow Q j z ∧ SameRow Q v e ∧ SameRow Q g e := by
  have nn := norm_pair_axis w pn
  have rn := nn.1
  have sn := aq_star w nn nn
  have read := fun {x v r : X} => hs_decode_pair (x:=x) (y:=v) (a:=r) w k' l' am_refl
  have grp := an_group w
  constructor
  · rintro ⟨ve,ge,⟨_,_,yg,vj,area⟩,a,c,i,jj,jy,nz,add⟩
    have jny := (ag_rows w (am_congr w vj am_one_left ve am_refl) am_refl
      (am_congr w yg (am_one_right w (ad_axis w yg)) am_refl ge)).mp area
    have rj := az_diff_axis w rn (ad_axis w yg) (an_swap w jny)
    obtain ⟨r,jn,_⟩ := am_total w rj n
    obtain ⟨b,ar⟩ := grp.reversible.toProbeSum.total a r
    have jb := ah_add_right w (read.mpr jj) (hs_pair_product w sn jn) jny ar
    have ri := grp.cancel ar add (ap_unique w jb (read.mpr jy))
    have jz := (am_cancel w live (aq_comm w jn rn) nz).mpr ri
    exact ⟨grp.single ((ag_rows w jz am_refl am_refl).mp jny) zn,jz,ve,ge⟩
  rintro ⟨yt,jz,ve,ge⟩
  have rt := an_sum_axis w rz rn zn
  have jny := (ag_rows w (am_rev jz) am_refl (am_rev yt)).mp zn
  have yg := am_move w (am_one_right w rt) (am_rev yt) (am_rev ge) (am_rev yt)
  have vj := am_move w (am_one_left (x:=j)) (am_rev ve) am_refl am_refl
  obtain ⟨a,jj,_⟩ := ap_total w j j
  obtain ⟨i,nz,_⟩ := am_total w rn z
  obtain ⟨c,add⟩ := grp.reversible.toProbeSum.total a i
  have jn := am_move w (aq_comm w nz rz) (am_rev jz) am_refl am_refl
  have jy := ah_add_right w jj (hs_pair_product w sn jn) jny add
  exact ⟨ve,ge,⟨y,j,yg,vj,jny⟩,a,c,i,read.mp jj,read.mp jy,nz,add⟩

/-- Read both basis columns directly from the same two faces. -/
theorem probe_columns_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (fr : PlaneFrame Q e o e e b) (dd : am_mul Q e o d d z)
    (pn : NormAt Q e o p n) (live : ¬ SameRow Q n o) :
    (PrimeProbe Q e o K L b d p e o y ∧ PrimeProbe Q e o K L b d o e o j ∧
     PrimeProbe Q e o K L b d p o e v ∧ PrimeProbe Q e o K L b d o o e g) ↔
      ColumnTests Q e o K L z n y j v g := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have rz := am_closed w dd (ad_axis w dd)
  obtain ⟨t,_,zn,_⟩ := ah_sum w rz (norm_pair_axis w pn).1
  have oo : NormAt Q e o o o := ⟨o,am_star_zero,am_zero_left⟩
  have first := prime_probe_value (v:=y) w k' l' fr dd pn zn am_one_left (am_null w) (zero t).2
  have second := prime_probe_value (v:=j) w k' l' fr dd oo (zero z).2 am_one_left (am_null w) (zero z).2
  have third := prime_probe_value (v:=v) w k' l' fr dd pn zn am_zero_left am_unit (zero e).1
  have fourth := prime_probe_value (v:=g) w k' l' fr dd oo (zero z).2 am_zero_left am_unit (zero e).1
  have tests := column_tests_iff (y:=y) (j:=j) (v:=v) (g:=g) w k' l' rz pn live zn
  exact ⟨fun ⟨h,i,k,l⟩ => tests.mpr ⟨first.mp h,second.mp i,third.mp k,fourth.mp l⟩,
    fun h => (tests.mp h).elim fun a rest =>
      ⟨first.mpr a,second.mpr rest.1,third.mpr rest.2.1,fourth.mpr rest.2.2⟩⟩

#print axioms ColumnTests
#print axioms column_tests_iff
#print axioms probe_columns_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
