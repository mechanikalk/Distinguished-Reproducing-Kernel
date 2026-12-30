import BPyReturn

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

/-- At a covered index the cleared entry is characterized by the
    index times its value when the mark survives, and is zero otherwise. -/
theorem bmd_ones_at (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hl : rc_count Q e o l) (cover : BACovers Q e o x l)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dx : Within Q e o d x)
    (read : BNpPart Q e o (BSpRough Q e o t (BAOnes Q e)) l d v) :
    (BSpAvoid Q e o t d → am_mul Q e o d v l) ∧
    (¬ BSpAvoid Q e o t d → SameRow Q v o) := by
  have data := bsp_rough_data w (ba_ones w) ht nt
  obtain ⟨_,a,mark,rule⟩ := bmag_rule w data (fun _ _ _ _ hit => bsz_cover_rough w hit)
    hl cover d v hd nd dx read
  constructor
  · intro keep
    have ae := (mark.resolve_left (fun no => no.1 keep)).2
    exact rule l (am_move w (am_one_right w (cd_axis w hl)) am_refl (am_rev ae) am_refl)
  intro miss
  have ao := (mark.resolve_right (fun ok => miss ok.1)).2
  have dv := rule o (am_move w (am_zero_right w (cd_axis w hl)) am_refl (am_rev ao) am_refl)
  exact (am_cancel w nd dv (am_zero_right w (cd_axis w hd))).mpr am_refl

/-- Multiplying by p restores exactly the preceding cleared entry
    for every multiple of p, including multiples of higher powers. -/
theorem bmd_ones_term (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hp : CountPrime Q e o p) (pt : am_mul Q e o p t g) (miss : ¬ CountDvd Q e o p t)
    (hl : rc_count Q e o l) (cover : BACovers Q e o x l)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dx : Within Q e o d x)
    (old : BNpPart Q e o (BSpRough Q e o t (BAOnes Q e)) l d u)
    (new : BNpPart Q e o (BSpRough Q e o g (BAOnes Q e)) l d v)
    (stride : BKStride Q e o (BNpPart Q e o (BSpRough Q e o t (BAOnes Q e)) l) p d b)
    (pv : am_mul Q e o p v m) (pu : am_mul Q e o p u n) : IntrinsicSum Q m b n := by
  have left := bmd_ones_at w ht nt hl cover hd nd dx old
  have right := bmd_ones_at w (count_mul w hp.1 ht pt) (aq_live w pt hp.2.1 nt)
    hl cover hd nd dx new
  have pick := bsp_avoid_more w hp ht pt d
  rcases stride with ⟨a,ha,pa,hit⟩ | ⟨no,bo⟩
  · have na : ¬ SameRow Q a o := fun ao => nd ((am_zero w pa).mpr (.inr ao))
    have ax := within_trans w (divisor_within w ha nd ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩) dx
    have before := bmd_ones_at w ht nt hl cover ha na ax hit
    have vo := right.2 (fun active => (pick.mp active).2 ⟨a,ha,pa⟩)
    have mo := (am_zero w pv).mpr (.inr vo)
    refine an_swap w ((rc_add_zero w mo).mpr ?_)
    have keep := bsp_avoid_mul w hp ha pa miss
    rcases bsp_avoid_cases w ht nt ha with ok | off
    · have an := bhc_assoc w (aq_comm w pa (cd_axis w ha)) pu (left.1 (keep.mpr ok))
      exact (am_cancel w na (before.1 ok) an).mpr am_refl
    have uo := left.2 (fun live => off (keep.mp live))
    exact am_trans (before.2 off) (am_rev ((am_zero w pu).mpr (.inr uo)))
  refine (rc_add_zero w bo).mpr (am_congr w pv pu am_refl ?_)
  rcases bsp_avoid_cases w ht nt hd with ok | off
  · exact (am_cancel w nd (right.1 (pick.mpr ⟨ok,no⟩)) (left.1 ok)).mpr am_refl
  exact am_trans (right.2 (fun live => off (pick.mp live).1)) (am_rev (left.2 off))

#print axioms bmd_ones_at
#print axioms bmd_ones_term
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
