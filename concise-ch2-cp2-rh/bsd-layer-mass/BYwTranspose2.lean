import BYwTranspose1
import BYwCharge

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

/-- Multiplying a divisibility observation by c gives exactly the
    amount recorded for that source, including a missed observation. -/
theorem byw_mark_part (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (hj : rc_count Q e o j)
    (ji : IntrinsicSum Q j e i) (sj : am_mul Q e o s j x) (xm : IntrinsicSum Q x e m)
    (read : BFsKeep Q o (BYwMark Q e o s a) (BAOnes Q e) i t)
    (ct : am_mul Q e o c t y) : BYwPart Q e o a m c y := by
  rcases read with ⟨⟨b,v,n,_,bi,sb,vn,dvd⟩,te⟩|⟨miss,to'⟩
  · have vx := am_congr w sb sj am_refl (rc_injective w bi ji am_refl)
    have nm := (an_group w).single ((ag_rows w vx am_refl am_refl).mp vn) xm
    exact .inl ⟨cd_move w dvd am_refl nm,am_congr w ct (am_one_right w (cd_axis w hc)) am_refl te⟩
  exact .inr ⟨fun hit => miss ⟨j,x,m,hj,ji,sj,xm,hit⟩,(am_zero w ct).mpr (.inr to')⟩

/-- On the inactive part of the root test the entire column is zero. -/
theorem byw_cell_idle (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hl : rc_count Q e o l)
    (root : BWnRoot Q e o p j) (pp : am_mul Q e o p p q)
    (skip : Within Q e o j J ∨ ¬ CountDvd Q e o j l)
    (scan : BOScan Q e o (fun i y => BYwCell Q e o J k l s i p y) o n z) :
    SameRow Q z o := by
  refine bk_zero w ?_ scan
  rintro i y _ _ ⟨_,_,_,_,_,_,_,fee⟩
  exact byw_fee_same w hJ hl am_refl am_refl fee ⟨j,q,root,pp,.inl ⟨skip,am_refl⟩⟩

/-- At an active column, adding the two marked prices gives the very
    same reading, even when both tests are positive at the same index. -/
theorem byw_cell_cost (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hl : rc_count Q e o l)
    (root : BWnRoot Q e o p j) (pp : am_mul Q e o p p q)
    (gt : Smaller Q e o J j) (jl : CountDvd Q e o j l)
    (kl : am_mul Q e o k l g) (jc : am_mul Q e o j c g) (hc : rc_count Q e o c)
    (first : ∃ h, BFsKeep Q o (BYwMark Q e o s p) (BAOnes Q e) i h ∧ am_mul Q e o c h v)
    (second : ∃ h, BFsKeep Q o (BYwMark Q e o s q) (BAOnes Q e) i h ∧ am_mul Q e o l h t)
    (cell : BYwCell Q e o J k l s i p z) : IntrinsicSum Q v t z := by
  obtain ⟨b,x,m,hb,bi,sb,xm,fee⟩ := cell
  obtain ⟨_,one,ch⟩ := first
  obtain ⟨_,two,lh⟩ := second
  obtain ⟨y,vt⟩ := (an_group w).reversible.toProbeSum.total v t
  have other : BYwFee Q e o J k l m p y :=
    ⟨j,q,root,pp,.inr ⟨gt,jl,g,c,v,t,kl,jc,hc,byw_mark_part w hc hb bi sb xm one ch,
      byw_mark_part w hl hb bi sb xm two lh,vt⟩⟩
  exact (ag_rows w am_refl am_refl (byw_fee_same w hJ hl am_refl am_refl other fee)).mp vt

/-- The two multiplicities in this column are read by the two
    progression scans with the original coefficients. -/
theorem byw_cell_sum (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k) (hl : rc_count Q e o l)
    (hs : rc_count Q e o s) (hn : rc_count Q e o n)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (root : BWnRoot Q e o p j) (pp : am_mul Q e o p p q)
    (gt : Smaller Q e o J j) (jl : CountDvd Q e o j l)
    (kl : am_mul Q e o k l g) (jc : am_mul Q e o j c g) (hc : rc_count Q e o c)
    (scan : BOScan Q e o (fun i y => BYwCell Q e o J k l s i p y) o n z) :
    ∃ h i v t,
      BOScan Q e o (BFsKeep Q o (BYwMark Q e o s p) (BAOnes Q e)) o n h ∧
      BOScan Q e o (BFsKeep Q o (BYwMark Q e o s q) (BAOnes Q e)) o n i ∧
      am_mul Q e o c h v ∧ am_mul Q e o l i t ∧ IntrinsicSum Q v t z := by
  have second := byw_mark_data w hs (count_mul w hp hp pp)
  obtain ⟨h,left⟩ := bo_exists w (byw_mark_data w hs hp) (rc_null am_refl) hn
  obtain ⟨i,right⟩ := bo_exists w second (rc_null am_refl) hn
  obtain ⟨v,ch,first⟩ := bmd_slice_scan w hc left
  obtain ⟨t,li,last⟩ := bmd_slice_scan w hl right
  exact ⟨h,i,v,t,left,right,ch,li,bk_sum w (bmd_slice_data w second hl)
    (byw_cell_cols w hJ hk hl hs p hp np)
    (fun _ _ _ _ _ _ => byw_cell_cost w hJ hl root pp gt jl kl jc hc) first last scan⟩

#print axioms byw_mark_part
#print axioms byw_cell_idle
#print axioms byw_cell_cost
#print axioms byw_cell_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
