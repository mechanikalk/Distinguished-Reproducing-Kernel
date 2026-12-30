import BXdPack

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

/-- The quotient t/d on divisors of t. No division is requested at a miss. -/
def BXdPrice (Q : X → X → Prop) (e o t d v : X) : Prop :=
  (CountDvd Q e o d t ∧ rc_count Q e o v ∧ am_mul Q e o d v t) ∨
    (¬ CountDvd Q e o d t ∧ SameRow Q v o)

theorem bxd_data (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t) :
    BOData Q e o (BXdPrice Q e o t) := by
  refine ⟨?_,?_,?_⟩
  · intro d hd _
    rcases cd_decide w hd ht with hit|miss
    · obtain ⟨v,hv,dv⟩ := hit
      exact ⟨v,.inl ⟨⟨v,hv,dv⟩,hv,dv⟩⟩
    exact ⟨o,.inr ⟨miss,am_refl⟩⟩
  · rintro _ _ _ _ (⟨_,hv,_⟩|⟨_,vo⟩)
    · exact .inl hv
    exact .inl (rc_null vo)
  rintro a b u v _ na ab (⟨at',_,au⟩|⟨mt,uo⟩) (⟨bt,_,bv⟩|⟨miss,vo⟩)
  · exact (am_cancel w na au (am_move w bv (am_rev ab) am_refl am_refl)).mpr am_refl
  · exact (miss (cd_move w at' ab am_refl)).elim
  · exact (mt (cd_move w bt (am_rev ab) am_refl)).elim
  exact am_trans uo (am_rev vo)

/-- At the common endpoint t², a retained spacing d scans t/d full
    periods. A discarded spacing has the zero scan. -/
theorem bxd_row (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (base : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (price : BXdPrice Q e o t d v) (mv : am_mul Q e o m v x)
    (tt : am_mul Q e o t t y) :
    BOScan Q e o (BXdSlot Q e o t d) o y x := by
  have hy := count_mul w ht ht tt
  obtain ⟨z,read⟩ := bo_exists w (bxd_rows w ht nt hd nd) (rc_null am_refl) hy
  refine ba_fold_move w read ?_
  rcases price with ⟨dt,hv,dv⟩|⟨miss,vo⟩
  · have data := bsp_rough_data w (ba_ones w) ht nt
    have stride := bk_stride w data hd nd
    obtain ⟨z',direct⟩ := bo_exists w stride (rc_null am_refl) hy
    have zz := bo_prefix (F := BXdSlot Q e o t d) w am_refl (fun i j a b hi ni _ ij hit actual =>
      stride.2.2 i j a b hi ni ij
        (hit.resolve_right (fun fail => fail.1 dt)).2 actual) read direct am_refl
    obtain ⟨q,hq,vt⟩ := cd_mul w hv ht
    have vm := bds_period w ht nt hv vt base
      (bds_stride w data hd nd hq (bhc_assoc w dv vt tt) direct)
    exact am_trans zz (am_congr w vm (aq_comm w mv (cd_axis w hv)) am_refl am_refl)
  have zo := bk_zero (F := BXdSlot Q e o t d) w
    (fun _ _ _ _ hit => (hit.resolve_left (fun yes => miss yes.1)).2) read
  exact am_trans zo (am_rev ((am_zero w mv).mpr (.inr vo)))

/-- Disjointness bounds m times the sum of t/d over all divisors of
    t encountered by the scan, uniformly in the scan endpoint. -/
theorem bxd_price (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hn : rc_count Q e o n)
    (base : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m)
    (scan : BOScan Q e o (BXdPrice Q e o t) o n s)
    (ms : am_mul Q e o m s x) (tt : am_mul Q e o t t y) : Within Q e o x y := by
  refine bxd_pack w ht nt hn (count_mul w ht ht tt) ?_
  refine scan (fun b u => ∀ z, am_mul Q e o m u z →
    BOScan Q e o (fun i v => BOScan Q e o (BXdSlot Q e o t i) o y v) o b z)
    (fun _ _ bo uo _ mu => bo_start bo ((am_zero w mu).mpr (.inr uo))) ?_ x ms
  intro a d u r ha ih ad step z mr
  have hd := rc_succ ha ad
  obtain ⟨div0,v,price,uv⟩ := step.resolve_right (fun miss => miss.1 (cd_zero w hd am_refl))
  obtain ⟨U,mu,_⟩ := am_total w (ad_axis w ms) u
  obtain ⟨V,mv,_⟩ := am_total w (ad_axis w ms) v
  exact bo_next ha (ih U mu) ad (.inl ⟨div0,V,bxd_row w ht nt base hd (roc_live w ha ad)
    price mv tt,ag_distrib w uv mu mv mr⟩)

#print axioms BXdPrice
#print axioms bxd_data
#print axioms bxd_row
#print axioms bxd_price
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
