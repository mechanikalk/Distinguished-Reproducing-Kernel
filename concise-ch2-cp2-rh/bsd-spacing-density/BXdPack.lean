import BMcReturn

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
variable {E₀ : X → Prop}

/-- Retain spacing i exactly when i divides the period. A surviving
    index then has the form i times a count avoiding that period. -/
def BXdSlot (Q : X → X → Prop) (e o t i m v : X) : Prop :=
  (CountDvd Q e o i t ∧ BKStride Q e o (BSpRough Q e o t (BAOnes Q e)) i m v) ∨
    (¬ CountDvd Q e o i t ∧ SameRow Q v o)

theorem bxd_rows (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) :
    BOData Q e o (BXdSlot Q e o t i) :=
  bfs_keep (C := fun _ => CountDvd Q e o i t) w
    (bk_stride w (bsp_rough_data w (ba_ones w) ht nt) hi ni)
    ⟨fun _ _ _ => cd_decide w hi ht,fun _ _ _ _ _ => Iff.rfl⟩

theorem bxd_columns (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    BOData Q e o (fun i z => BXdSlot Q e o t i m z) :=
  bfs_keep (C := fun i => CountDvd Q e o i t) w
    (bk_column w (bsp_rough_data w (ba_ones w) ht nt) hm nm)
    ⟨fun _ hi _ => cd_decide w hi ht,
      fun _ _ _ _ ij => ⟨fun it => cd_move w it ij am_refl,
        fun jt => cd_move w jt (am_rev ij) am_refl⟩⟩

/-- In a fixed column only the greatest common divisor can contribute.
    The running scan remembers whether that index was already reached. -/
theorem bxd_column (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hm : rc_count Q e o m)
    (scan : BOScan Q e o (fun i z => BXdSlot Q e o t i m z) o b u) :
    SameRow Q u o ∨ SameRow Q u e := by
  obtain ⟨g,gcd⟩ := count_gcd w hm ht
  have result : SameRow Q u o ∨ (SameRow Q u e ∧ Within Q e o g b) := by
    refine scan (fun i y => SameRow Q y o ∨ (SameRow Q y e ∧ Within Q e o g i))
      (fun _ _ _ yo => .inl yo) ?_
    intro a i x y ha prev ai step
    have hi := rc_succ ha ai
    obtain ⟨_,z,slot,xz⟩ := step.resolve_right (fun no => no.1 (cd_zero w hi am_refl))
    rcases hs_row_cases w z o with zo|nz
    · have yx := am_rev ((rc_add_zero w zo).mp xz)
      rcases prev with xo|⟨xe,ga⟩
      · exact .inl (am_trans yx xo)
      exact .inr ⟨am_trans yx xe,within_trans w ga ⟨e,count_one w,ai⟩⟩
    obtain ⟨it,hit⟩ := slot.resolve_right (fun miss => nz miss.2)
    obtain ⟨ze,gi⟩ := bds_pack_hit w nt gcd hi it hit nz
    have xo := prev.resolve_right (fun old => read_no_back w
      ⟨e,count_one w,am_one_live w,(ag_rows w am_refl am_refl (am_rev gi)).mp ai⟩ old.2)
    exact .inr ⟨am_trans (am_rev ((rc_add_zero w xo).mp (an_swap w xz))) ze,
      o,rc_null am_refl,(rc_add_zero w am_refl).mpr gi⟩
  exact result.elim (fun h => .inl h) (fun h => .inr h.1)

/-- Swapping the scans bounds all retained rows by the number of
    available columns. Neither endpoint needs to divide the period. -/
theorem bxd_pack (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hb : rc_count Q e o b) (hn : rc_count Q e o n)
    (scan : BOScan Q e o (fun i z => BOScan Q e o (BXdSlot Q e o t i) o n z) o b u) :
    Within Q e o u n := by
  have rows := fun (i : X) => bxd_rows (i := i) w ht nt
  have cols := fun (m : X) => bxd_columns (m := m) w ht nt
  have transpose := bk_scan_data (R':=fun m i z => BXdSlot Q e o t i m z) w cols rows hb
  obtain ⟨v,read⟩ := bo_exists w transpose (rc_null am_refl) hn
  have uv := bk_swap (R':=BXdSlot Q e o t) w rows cols hb hn scan read
  refine within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr uv⟩ ?_
  refine read (fun m y => Within Q e o y m) ?_ ?_
  · intro m y mo yo
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans yo (am_rev mo))⟩
  intro a m x y ha ih am step
  have hm := rc_succ ha am
  obtain ⟨_,z,col,xz⟩ := step.resolve_right (fun no => no.1 (cd_zero w hm am_refl))
  obtain ⟨d,hd,xd⟩ := ih
  rcases bxd_column w ht nt hm col with zo|ze
  · have yx := am_rev ((rc_add_zero w zo).mp xz)
    exact within_trans w ⟨d,hd,(ag_rows w (am_rev yx) am_refl am_refl).mp xd⟩
      ⟨e,count_one w,am⟩
  exact ⟨d,hd,bp_swap w xd am ((ag_rows w am_refl ze am_refl).mp xz)⟩

#print axioms BXdSlot
#print axioms bxd_rows
#print axioms bxd_columns
#print axioms bxd_column
#print axioms bxd_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
