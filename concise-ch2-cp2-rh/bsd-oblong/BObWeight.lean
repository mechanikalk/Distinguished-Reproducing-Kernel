import BObWeightMix
import BObWeightSplit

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- At n + 1 = r(r+1), the weight beyond the r-th multiple has
    an exact main term and a nonnegative remainder. The two factors
    of the remainder are the interpolation weights of the scan. -/
theorem bob_weight_exact (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rs : IntrinsicSum Q r e s) (rS : am_mul Q e o r s N)
    (hn : rc_count Q e o n) (nN : IntrinsicSum Q n e N)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hi : rc_count Q e o i)
    (di : IntrinsicSum Q d i r) (ij : IntrinsicSum Q i e j)
    (read : BKAt Q e o (BLongAfter Q e o r) n d v)
    (ij' : am_mul Q e o i j x) (Nx : am_mul Q e o N x b)
    (dv : am_mul Q e o d v c) (cc : IntrinsicSum Q c c h)
    (dd : am_mul Q e o d d a) :
    ∃ R, rc_count Q e o R ∧ Within Q e o R a ∧ IntrinsicSum Q b R h ∧
      (CountDvd Q e o d N → SameRow Q R o) := by
  have grp := an_group w
  obtain ⟨_,q,f',l,u,A,B,a₁,b₁,g,_,_,⟨hq,hf,_,k,dq,kf⟩,fu,hl,lu,_,cur,
    scan,_,Ag,lA,uB,ab⟩ := bk_interpolate w (blong_after w hr) hd nd hn read
  have hu := rc_succ hf fu
  have ud : Within Q e o u d := ⟨l,hl,an_swap w lu⟩
  have ku := az_rotate w kf fu nN
  obtain ⟨z,hz,rz⟩ := bob_weight_quotient w hr rs rS hd nd ⟨i,hi,di⟩ hq dq ku ud
  obtain ⟨p,hp,dz⟩ := cd_mul w hd hz
  obtain ⟨m,y,pu,yl,my⟩ := bob_weight_split w hr rs rS hd hi di ij ij' Nx dq ku lu rz dz
  have tri := bob_weight_triangle w hr hz rz cur
  have gz := grp.cancel (blong_excess w hr hz rz scan) rz am_refl
  have Az := (ag_rows w am_refl gz am_refl).mp Ag
  obtain ⟨v',vv⟩ := grp.reversible.toProbeSum.total v v
  obtain ⟨k',_,lz⟩ := cd_mul w hl hz
  obtain ⟨j',_,mz⟩ := cd_mul w (count_add w hp hu pu) hz
  have mix := bob_weight_mix w hz hl hu lu dz pu tri Az lA uB ab vv lz mz
  obtain ⟨R,hR,prod⟩ := cd_mul w hl hu
  obtain ⟨t,_,ld⟩ := cd_mul w hl hd
  have bound := within_trans w (be_mono w hl ud prod ld)
    (be_mono w hd ⟨u,hu,lu⟩ (aq_comm w ld (cd_axis w hd)) dd)
  refine ⟨R,hR,bound,bob_weight_product w hd hl hu hp dz pu yl my prod vv dv cc lz mz mix,?_⟩
  intro hit
  have du := cd_diff w hd hu ⟨q,hq,dq⟩ hit ku
  have eq := count_bound_antisymm w ud (divisor_within w hd (roc_live w hf fu) du)
  have lo := grp.cancel (an_swap w lu) ((rc_add_zero w am_refl).mpr eq) am_refl
  exact (am_zero w prod).mpr (.inl lo)

/-- Retain only the size and the sign of the interpolation remainder. -/
theorem bob_weight (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rs : IntrinsicSum Q r e s) (rS : am_mul Q e o r s N)
    (hn : rc_count Q e o n) (nN : IntrinsicSum Q n e N)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hi : rc_count Q e o i)
    (di : IntrinsicSum Q d i r) (ij : IntrinsicSum Q i e j)
    (read : BKAt Q e o (BLongAfter Q e o r) n d v)
    (ij' : am_mul Q e o i j x) (Nx : am_mul Q e o N x b)
    (dv : am_mul Q e o d v c) (cc : IntrinsicSum Q c c h)
    (dd : am_mul Q e o d d a) :
    ∃ R, rc_count Q e o R ∧ Within Q e o R a ∧ IntrinsicSum Q b R h := by
  obtain ⟨R,hR,bound,total,_⟩ :=
    bob_weight_exact w hr rs rS hn nN hd nd hi di ij read ij' Nx dv cc dd
  exact ⟨R,hR,bound,total⟩

#print axioms bob_weight_exact
#print axioms bob_weight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
