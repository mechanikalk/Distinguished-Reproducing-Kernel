import BLRest
import BLMark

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- At its first multiple a spacing contributes its weight. Separate
    both the first and the last terms of the same scan. -/
theorem bl_cut (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (coeff : BOData Q e o G) (ret : BLReturn Q e o F G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (ne : ¬ SameRow Q n e)
    (ha : rc_count Q e o a) (an' : IntrinsicSum Q a e n) (gn : G n c)
    (total : BOTotal Q e o F n u) (mid : BOScan Q e o (BLRest Q e o F G n) o a s)
    (index : BOTotal Q e o (BLIndex Q) n z) (sc : IntrinsicSum Q s c t) :
    IntrinsicSum Q u t z := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨b,line⟩ := (bk_at_data w data hn).1 n hn nn
  have last := bk_single w data unit hn nn (rc_null am_refl) ⟨n,hn,nn,(zero n).1⟩
    (zero n).2 line
  have eb := (an_group w).single (zero e).1 last
  have rc := am_star_axis w (whole_real w (coeff.2.1 n c hn nn gn))
  have term : BLRest Q e o F G n n c := .inr ⟨ne,c,b,gn,line,
    am_move w (am_one_right w rc) am_refl eb am_refl⟩
  exact bl_drop w data unit coeff ret hn nn total
    (bo_next ha mid an' (.inl ⟨cd_zero w hn am_refl,c,term,sc⟩)) index

/-- Read the same affine count as the exact final summand needed
    after the original total and all intermediate spacings. -/
theorem bl_cells (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (coeff : BOData Q e o G) (ret : BLReturn Q e o F G)
    (hp : CountPrime Q e o p) (eq : ∀ v, G p v → SameRow Q v c)
    (ha : rc_count Q e o a) (ap : IntrinsicSum Q a e p)
    (total : BOTotal Q e o F p u) (mid : BOScan Q e o (BLRest Q e o F G p) o a s)
    (index : BOTotal Q e o (BLIndex Q) p z) (sc : IntrinsicSum Q s c t) :
    IntrinsicSum Q u t z := by
  obtain ⟨v,gp⟩ := coeff.1 p hp.1 hp.2.1
  exact bl_cut w data unit coeff ret hp.1 hp.2.1 hp.2.2.1 ha ap gp total mid index
    ((ag_rows w am_refl (eq v gp) am_refl).mpr sc)

#print axioms bl_cut
#print axioms bl_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
