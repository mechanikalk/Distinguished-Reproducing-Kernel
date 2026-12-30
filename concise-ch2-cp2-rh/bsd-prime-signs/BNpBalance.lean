import BNpScan
import BNpCharge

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

/-- Every covered prefix, before any growth hypothesis. Here s is
    the signed sum, u the sum of positive parts, v the negative charge
    on prime powers alone. The original unit forces l ≤ u. The deficit c
    satisfies l·s + c = l·u and c ≤ u·v. -/
theorem bnp_balance (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (fac : BBFactors Q e o F)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hl : rc_count Q e o l) (cover : BACovers Q e o n l)
    (scan : BOScan Q e o (BSpSlice Q e o (BSpRough Q e o t F) l) o n s) :
    ∃ u v p b c z, BOScan Q e o (BNpPart Q e o (BSpRough Q e o t F) l) o n u ∧
      BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o t F)) l) o n v ∧
      Within Q e o l u ∧ am_mul Q e o l u p ∧ am_mul Q e o l s b ∧
      IntrinsicSum Q b c p ∧ am_mul Q e o u v z ∧ Within Q e o c z := by
  have src := bsp_rough_data w data ht nt
  have pos := bnp_part w src hl
  have unit := bsp_rough_one w ht nt one
  have cost := bnp_part w (bnp_flip w (bnp_only w src)) hl
  obtain ⟨u,r,p,b,c,left,mix,lu,ls,bc,cr⟩ := bnp_scan w data one fac ht nt hl scan
  obtain ⟨v,right⟩ := bo_exists w cost (rc_null am_refl) hn
  have charge := bnp_charge w hl cover right
  have first : BNpPart Q e o (BSpRough Q e o t F) l e l :=
    .inr ⟨l,e,hl,am_one_left,unit,.inl ⟨count_one w,am_one_right w (cd_axis w hl)⟩⟩
  have le := bnp_sum_hit w pos (fun _ _ _ _ => bnp_count w)
    hn left (count_one w) (am_one_live w) (be_pos w hn nn) first
  obtain ⟨a,ha,la⟩ := le
  obtain ⟨z,_,uv⟩ := cd_mul w (count_add w hl ha la) (ba_count w charge)
  exact ⟨u,v,p,b,c,z,left,charge,⟨a,ha,la⟩,lu,ls,bc,uv,within_trans w cr
    (bnp_box w pos cost (fun _ _ _ _ => bnp_count w) (fun _ _ _ _ => bnp_count w)
      hn left right mix uv)⟩

/-- When the signed sum drops below half a unit, the negative
    prime powers alone must supply at least half a unit. -/
theorem bnp_half (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e a)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (hv : rc_count Q e o v)
    (le : Within Q e o l u) (lu : am_mul Q e o l u p)
    (ls : am_mul Q e o l s b) (bc : IntrinsicSum Q b c p)
    (uv : am_mul Q e o u v z) (cz : Within Q e o c z)
    (as' : am_mul Q e o a s x) (low : Smaller Q e o x l)
    (av : am_mul Q e o a v y) : Within Q e o l y := by
  obtain ⟨i,hi,li⟩ := le
  have hu := count_add w hl hi li
  have nu : ¬ SameRow Q u o := fun uo => nl (ro_proper w (roc_nonnegative w hl)
    (roc_nonnegative w hi) ((ag_rows w am_refl am_refl uo).mp li)).1
  obtain ⟨j,hj,_,xj⟩ := low
  obtain ⟨r,lx,_⟩ := am_total w (cd_axis w hl) x
  have bb := ag_distrib w (ad_right w (an_group w) two am_one_left am_one_left as') ls ls lx
  obtain ⟨d,hd,rd⟩ := be_mono w hl (within_trans w ⟨j,hj,xj⟩ ⟨i,hi,li⟩) lx lu
  have before : Within Q e o b c := ⟨d,hd,an_swap w (az_difference w rd bc bb)⟩
  have hy := count_mul w (rc_succ (count_one w) two) hv av
  obtain ⟨m,_,uy⟩ := cd_mul w hu hy
  have zz := ag_distrib w (ad_right w (an_group w) two am_one_left am_one_left av) uv uv uy
  exact be_order w hu nu hl hy (aq_comm w lu (cd_axis w hu)) uy
    (bds_harmonic_add w (within_trans w before cz) cz bc zz)

#print axioms bnp_balance
#print axioms bnp_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
