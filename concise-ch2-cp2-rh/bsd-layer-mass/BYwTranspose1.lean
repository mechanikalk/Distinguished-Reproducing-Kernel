import BYwLoss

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Follow the same successor j+1 through the multiplication sj and
    the successor sj+1, then read the debt of that one source. -/
def BYwLine (Q : X → X → Prop) (e o J k l u s i z : X) : Prop :=
  ∃ j x m, rc_count Q e o j ∧ IntrinsicSum Q j e i ∧ am_mul Q e o s j x ∧
    IntrinsicSum Q x e m ∧ BYwDebt Q e o J k l u m z

/-- At that index and divisor, retain precisely the fee used by the debt. -/
def BYwCell (Q : X → X → Prop) (e o J k l s i p z : X) : Prop :=
  ∃ j x m, rc_count Q e o j ∧ IntrinsicSum Q j e i ∧ am_mul Q e o s j x ∧
    IntrinsicSum Q x e m ∧ BYwFee Q e o J k l m p z

theorem byw_line_count (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k) (hl : rc_count Q e o l)
    (hs : rc_count Q e o s) (line : BYwLine Q e o J k l u s i z) :
    rc_count Q e o z := by
  obtain ⟨_,_,_,hj,_,sj,xm,debt⟩ := line
  exact byw_debt_count w hJ hk hl (rc_succ (count_mul w hs hj sj) xm) debt

theorem byw_line_data (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k) (hl : rc_count Q e o l)
    (hu : rc_count Q e o u) (hs : rc_count Q e o s) :
    BOData Q e o (BYwLine Q e o J k l u s) := by
  refine ⟨?_,fun _ _ _ _ read => .inl (byw_line_count w hJ hk hl hs read),?_⟩
  · intro i hi ni
    obtain ⟨j,hj,ji⟩ := (rc_cases hi).resolve_left ni
    obtain ⟨x,hx,sj⟩ := cd_mul w hs hj
    obtain ⟨m,xm⟩ := (an_group w).reversible.toProbeSum.total x e
    obtain ⟨z,debt⟩ := bo_exists w (byw_fee_data w hJ hk hl (rc_succ hx xm)) (rc_null am_refl) hu
    exact ⟨z,j,x,m,hj,ji,sj,xm,debt⟩
  rintro i b z t _ _ ib ⟨j,x,m,_,ji,sj,xm,left⟩ ⟨a,y,n,_,ab,sa,yn,right⟩
  have xy := am_congr w sj sa am_refl (rc_injective w ji ab ib)
  have mn := (an_group w).single ((ag_rows w xy am_refl am_refl).mp xm) yn
  exact bo_prefix w am_refl (fun _ _ _ _ _ _ _ pq => byw_fee_same w hJ hl pq mn)
    left right am_refl

theorem byw_cell_count (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k) (hl : rc_count Q e o l)
    (hs : rc_count Q e o s) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (cell : BYwCell Q e o J k l s i p z) : rc_count Q e o z := by
  obtain ⟨_,_,_,hj,_,sj,xm,fee⟩ := cell
  exact byw_fee_count w hJ hk hl (rc_succ (count_mul w hs hj sj) xm) hp np fee

theorem byw_cell_same (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hl : rc_count Q e o l)
    (ib : SameRow Q i b) (pq : SameRow Q p q)
    (left : BYwCell Q e o J k l s i p z) (right : BYwCell Q e o J k l s b q t) :
    SameRow Q z t := by
  obtain ⟨j,x,m,_,ji,sj,xm,first⟩ := left
  obtain ⟨a,y,n,_,ab,sa,yn,second⟩ := right
  have xy := am_congr w sj sa am_refl (rc_injective w ji ab ib)
  exact byw_fee_same w hJ hl pq
    ((an_group w).single ((ag_rows w xy am_refl am_refl).mp xm) yn) first second

theorem byw_cell_exists (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k) (hl : rc_count Q e o l)
    (hs : rc_count Q e o s) (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) :
    ∃ z, BYwCell Q e o J k l s i p z := by
  obtain ⟨j,hj,ji⟩ := (rc_cases hi).resolve_left ni
  obtain ⟨x,hx,sj⟩ := cd_mul w hs hj
  obtain ⟨m,xm⟩ := (an_group w).reversible.toProbeSum.total x e
  obtain ⟨z,fee⟩ := (byw_fee_data w hJ hk hl (rc_succ hx xm)).1 p hp np
  exact ⟨z,j,x,m,hj,ji,sj,xm,fee⟩

theorem byw_cell_rows (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k) (hl : rc_count Q e o l)
    (hs : rc_count Q e o s) (i : X) (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) :
    BOData Q e o (BYwCell Q e o J k l s i) :=
  ⟨fun _ => byw_cell_exists w hJ hk hl hs hi ni,
   fun _ _ hp np cell => .inl (byw_cell_count w hJ hk hl hs hp np cell),
   fun _ _ _ _ _ _ pq => byw_cell_same w hJ hl am_refl pq⟩

theorem byw_cell_cols (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k) (hl : rc_count Q e o l)
    (hs : rc_count Q e o s) (p : X) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) :
    BOData Q e o (fun i z => BYwCell Q e o J k l s i p z) :=
  ⟨fun _ hi ni => byw_cell_exists w hJ hk hl hs hi ni hp np,
   fun _ _ _ _ cell => .inl (byw_cell_count w hJ hk hl hs hp np cell),
   fun _ _ _ _ _ _ ib => byw_cell_same w hJ hl ib am_refl⟩

/-- Expand each debt in place and exchange the two finite scans.
    The endpoint and representative of the total are unchanged. -/
theorem byw_cell_swap (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k) (hl : rc_count Q e o l)
    (hs : rc_count Q e o s) (hn : rc_count Q e o n) (hu : rc_count Q e o u)
    (read : BOScan Q e o (BYwLine Q e o J k l u s) o n z) :
    BOData Q e o (fun p v => BOScan Q e o (fun i y => BYwCell Q e o J k l s i p y) o n v) ∧
    BOScan Q e o (fun p v => BOScan Q e o (fun i y => BYwCell Q e o J k l s i p y) o n v) o u z := by
  have rows := byw_cell_rows w hJ hk hl hs
  have cols := byw_cell_cols w hJ hk hl hs
  have first : BOScan Q e o (fun i v => BOScan Q e o (BYwCell Q e o J k l s i) o u v) o n z := by
    refine bqr_scan w ?_ read
    rintro i v _ _ _ ⟨j,x,m,hj,ji,sj,xm,debt⟩
    exact bqr_scan w (fun _ _ _ _ _ fee => ⟨j,x,m,hj,ji,sj,xm,fee⟩) debt
  have data := bk_scan_data (R':=fun p i y => BYwCell Q e o J k l s i p y) w cols rows hn
  obtain ⟨v,last⟩ := bo_exists w data (rc_null am_refl) hu
  have zv := bk_swap (R':=BYwCell Q e o J k l s) w rows cols hn hu first last
  exact ⟨data,ba_fold_move w last (am_rev zv)⟩

#print axioms BYwLine
#print axioms BYwCell
#print axioms byw_line_count
#print axioms byw_line_data
#print axioms byw_cell_count
#print axioms byw_cell_same
#print axioms byw_cell_exists
#print axioms byw_cell_rows
#print axioms byw_cell_cols
#print axioms byw_cell_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
