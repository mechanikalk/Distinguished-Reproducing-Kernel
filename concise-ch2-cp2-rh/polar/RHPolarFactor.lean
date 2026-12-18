import RHVolumeAction
import RHNodes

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- An angular factor acts on every oriented volume of scaled
    coordinate triples. The definition contains no exponent. -/
def PolarFactor (Q : X → X → Prop) (e o r p : X) :=
  ∀ A B Y U V Z i z, hp_det Q e o A B Y i →
    hp_smul Q e o r A U → hp_smul Q e o r B V → hp_smul Q e o r Y Z →
    (hp_det Q e o U V Z z ↔ am_mul Q e o p i z)

theorem polar_diagonal (w : rw_marked Q e o f M D P)
    (rp : hs_cube Q e o r p) : hp_det Q e o (r,o,o) (o,r,o) (o,o,r) p := by
  obtain ⟨m,rr,rm⟩ := rp
  have ar := ad_axis w rr
  have z := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oz := am_zero_right w ar
  exact ⟨⟨ar,am_null w,am_null w⟩,⟨am_null w,ar,am_null w⟩,⟨am_null w,am_null w,ar⟩,
    (o,o,m),⟨⟨o,o,am_zero_left,am_zero_left,(z o).1⟩,⟨o,o,am_zero_left,oz,(z o).1⟩,
      ⟨m,o,rr,am_zero_left,(z m).1⟩⟩,o,o,p,p,am_zero_left,am_zero_left,rm,(z p).1,(z p).1⟩

theorem polar_columns (w : rw_marked Q e o f M D P) {A U : X × X × X}
    (ax : hp_axes Q e A) (scale : hp_smul Q e o r A U) :
    hp_mulVec Q e o (r,o,o) (o,r,o) (o,o,r) A U := by
  have z := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have za := am_zero_right w ax.1
  have zb := am_zero_right w ax.2.1
  have zc := am_zero_right w ax.2.2
  exact ⟨⟨U.1,o,o,o,aq_comm w scale.1 ax.1,zb,zc,(z o).1,(z U.1).2⟩,
    ⟨o,U.2.1,o,U.2.1,za,aq_comm w scale.2.1 ax.2.1,zc,(z U.2.1).2,(z U.2.1).1⟩,
    ⟨o,o,U.2.2,U.2.2,za,zb,aq_comm w scale.2.2 ax.2.2,(z U.2.2).1,(z U.2.2).1⟩⟩

/-- Test the three coordinate axes for necessity. The converse
    applies the alternating volume law to arbitrary coordinate triples. -/
theorem polar_factor_iff (w : rw_marked Q e o f M D P) (ar : Aligned Q e r) :
    PolarFactor Q e o r p ↔ hs_cube Q e o r p := by
  constructor
  · intro h
    have unit := polar_diagonal w (show hs_cube Q e o e e from ⟨e,am_one_left,am_one_left⟩)
    have oz := am_zero_right w ar
    have re := am_one_right w ar
    obtain ⟨i,ri,_⟩ := denominator_cube w ar
    have pe := (h _ _ _ (r,o,o) (o,r,o) (o,o,r) e i unit ⟨re,oz,oz⟩
      ⟨oz,re,oz⟩ ⟨oz,oz,re⟩).mp (polar_diagonal w ri)
    have ip := am_congr w pe (am_one_right w (ad_axis w pe)) am_refl am_refl
    obtain ⟨m,rr,rm⟩ := ri
    exact ⟨m,rr,am_move w rm am_refl am_refl ip⟩
  intro rp A B Y U V Z i z vol au bv yz
  exact hp_volume_exact w (polar_diagonal w rp) vol
    (polar_columns w vol.1 au) (polar_columns w vol.2.1 bv) (polar_columns w vol.2.2.1 yz)

#print axioms PolarFactor
#print axioms polar_diagonal
#print axioms polar_columns
#print axioms polar_factor_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
