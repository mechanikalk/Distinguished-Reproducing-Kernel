import BMdSlice1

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

/-- The factor two on a restricted scan can be paid by doubling
    the clearing of the original row, retaining every other entry. -/
theorem bmd_upper (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (dstData : BOData Q e o H)
    (retain : ∀ n x, BSpAvoid Q e o t n → G n x → H n x)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hl : rc_count Q e o l) (cover : BACovers Q e o m l)
    (two : IntrinsicSum Q e e p) (pl : am_mul Q e o p l r)
    (left : BOScan Q e o (BNpPart Q e o (BSpRough Q e o t (BSmSize Q e o G)) l) o m u)
    (right : BOScan Q e o (BNpPart Q e o (BSmSize Q e o H) r) o m v) :
    ∃ z, am_mul Q e o p u z ∧ Within Q e o z v := by
  have hp := rc_succ (count_one w) two
  have hr := count_mul w hp hl pl
  have all := (bmag_clears w hp pl cover (bo_inside w)).2
  have raw := bmag_size_data w data
  have dst := bmag_size_data w dstData
  have out := bsp_rough_data w raw ht nt
  have pos : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o →
      BSpRough Q e o t (BSmSize Q e o G) i y → rc_count Q e o y := by
    rintro i y _ _ (⟨_,yo⟩|⟨_,hit⟩)
    · exact rc_null yo
    exact hit.1
  obtain ⟨z,pu,scaled⟩ := bmd_slice_scan w hp left
  refine ⟨z,pu,bmag_pack w (R := SameRow Q)
    (bmd_slice_data w (bnp_part w out hl) hp) (bnp_part w dst hr)
    (fun _ _ _ _ => bnp_count w) scaled right ?_
    (fun _ _ _ _ ia jb ab => am_trans ia (am_trans ab (am_rev jb)))⟩
  rintro i b hi ni im ⟨a,ia,pa⟩
  refine ⟨i,hi,ni,im,am_refl,?_⟩
  intro c ic
  obtain ⟨ha,x,ix,rule⟩ := bmag_rule w out pos hl cover i a hi ni im ia
  obtain ⟨hc,y,iy,rule'⟩ := bmag_rule w dst (fun _ _ _ _ h => h.1) hr all i c hi ni im ic
  have hx := pos i x hi ni ix
  have xy : Within Q e o x y := by
    rcases ix with ⟨_,xo⟩|⟨ok,hit⟩
    · exact ⟨y,iy.1,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
    obtain ⟨hx',a',ia',sign⟩ := hit
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (dst.2.2 i i x y hi ni am_refl ⟨hx',a',retain i a' ok ia',sign⟩ iy)⟩
  obtain ⟨d,hd,ld⟩ := cd_mul w hl hx
  obtain ⟨s,_,pd⟩ := cd_mul w hp hd
  obtain ⟨q,_,ry⟩ := cd_mul w hr iy.1
  exact be_order w hi ni (count_mul w hp ha pa) hc
    (packet_commute w pa (rule d ld) pd) (rule' q ry)
    (be_mono w hr xy (am_compose w pl ld pd) ry)

#print axioms bmd_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
