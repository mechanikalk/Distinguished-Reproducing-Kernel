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

/-- Multiplying every existing entry by a count gives a unique
    reading at every positive count. -/
theorem bmd_slice_data (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hc : rc_count Q e o c) :
    BOData Q e o (fun i y => ∃ x, F i x ∧ am_mul Q e o c x y) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi ni
    obtain ⟨x,ix⟩ := data.1 i hi ni
    obtain ⟨y,cy,_⟩ := am_total w (cd_axis w hc) x
    exact ⟨y,x,ix,cy⟩
  · rintro i y hi ni ⟨x,ix,cx⟩
    exact whole_mul w (.inl hc) (data.2.1 i x hi ni ix) cx
  rintro i j y z hi ni ij ⟨x,ix,cx⟩ ⟨a,ja,ca⟩
  exact am_congr w cx ca am_refl (data.2.2 i j x a hi ni ij ix ja)

/-- The same count multiplies the complete scan. -/
theorem bmd_slice_scan (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (read : BOScan Q e o F o n a) :
    ∃ b, am_mul Q e o c a b ∧
      BOScan Q e o (fun i y => ∃ x, F i x ∧ am_mul Q e o c x y) o n b := by
  have axis := cd_axis w hc
  refine read (fun i a => ∃ b, am_mul Q e o c a b ∧
    BOScan Q e o (fun i y => ∃ x, F i x ∧ am_mul Q e o c x y) o i b) ?_ ?_
  · intro i a io ao
    exact ⟨o,am_move w (am_zero_right w axis) am_refl (am_rev ao) am_refl,
      bo_start io am_refl⟩
  rintro i j a b hi ⟨u,ca,prev⟩ ij next
  obtain ⟨hit,x,jx,ax⟩ := next.resolve_right (fun no => no.1 (cd_zero w (rc_succ hi ij) am_refl))
  obtain ⟨v,cx,_⟩ := am_total w axis x
  obtain ⟨z,cb,_⟩ := am_total w axis b
  exact ⟨z,cb,bo_next hi prev ij (.inl ⟨hit,v,⟨x,jx,cx⟩,ag_distrib w ax ca cx cb⟩)⟩

/-- A prime added to the exclusion removes exactly the entries with
    indices divisible by it. This comparison even holds off the clearing. -/
theorem bmd_slice_split (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hp : CountPrime Q e o p) (pt : am_mul Q e o p t g)
    (hl : rc_count Q e o l) :
    ∀ i x y z, rc_count Q e o i → ¬ SameRow Q i o →
      BNpPart Q e o (BSpRough Q e o g G) l i x →
      BFsKeep Q o (CountDvd Q e o p) (BNpPart Q e o (BSpRough Q e o t G) l) i y →
      BNpPart Q e o (BSpRough Q e o t G) l i z → IntrinsicSum Q x y z := by
  have src := bnp_part w (bsp_rough_data w data ht nt) hl
  intro i x y z hi ni ix iy iz
  have avoid := bsp_avoid_more w hp ht pt i
  rcases iy with ⟨pi,iy⟩|⟨miss,yo⟩
  · have xo : SameRow Q x o := by
      rcases ix with ⟨_,xo⟩|⟨_,_,_,_,read,sign⟩
      · exact xo
      have ao := (read.resolve_right (fun hit => (avoid.mp hit.1).2 pi)).2
      rcases sign with ⟨_,mul⟩|⟨_,xo⟩
      · exact (am_zero w mul).mpr (.inr ao)
      exact xo
    exact an_swap w ((rc_add_zero w xo).mpr (src.2.2 i i y z hi ni am_refl iy iz))
  refine (rc_add_zero w yo).mpr (src.2.2 i i x z hi ni am_refl ?_ iz)
  rcases ix with ⟨no,xo⟩|⟨a,b,ha,ia,read,sign⟩
  · exact .inl ⟨no,xo⟩
  refine .inr ⟨a,b,ha,ia,?_,sign⟩
  rcases read with ⟨no,bo⟩|⟨keep,ib⟩
  · exact .inl ⟨fun hit => no (avoid.mpr ⟨hit,miss⟩),bo⟩
  exact .inr ⟨(avoid.mp keep).1,ib⟩

#print axioms bmd_slice_data
#print axioms bmd_slice_scan
#print axioms bmd_slice_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
