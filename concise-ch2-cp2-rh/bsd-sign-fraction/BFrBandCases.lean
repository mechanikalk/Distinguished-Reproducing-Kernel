import BFrTail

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

/-- Search for a violation only after the new lower cutoff.
    Earlier large slopes play no role in this comparison. -/
theorem bfr_band_cases (w : rw_marked Q e o f M D P) (src : BOData Q e o R)
    (hb : rc_count Q e o b) (hk : rc_count Q e o k)
    (hn : rc_count Q e o n) :
    BFrBand Q e o R b n k ∨ ∃ m x y, rc_count Q e o m ∧ ¬ SameRow Q m o ∧
      Within Q e o b m ∧ Within Q e o m n ∧ BOScan Q e o (BSmSize Q e o R) o m x ∧
      am_mul Q e o k m y ∧ Smaller Q e o y x := by
  have mag := bmag_size_data w src
  refine rc_induct hn (fun n => BFrBand Q e o R b n k ∨
    ∃ m x y, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ Within Q e o b m ∧ Within Q e o m n ∧
      BOScan Q e o (BSmSize Q e o R) o m x ∧ am_mul Q e o k m y ∧ Smaller Q e o y x) ?_ ?_
  · intro i io
    refine .inl ?_
    intro m x y hm _ mi read km
    have im : Within Q e o i m := ⟨m,hm,an_swap w ((rc_add_zero w io).mpr am_refl)⟩
    have mo := am_trans (count_bound_antisymm w mi im) io
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans (bk_empty w mo read) (am_rev ((am_zero w km).mpr (.inr mo))))⟩
  intro i j hi prior ij
  rcases prior with cap|⟨m,x,y,hm,nm,bm,mi,read,km,lt⟩
  · have hj := rc_succ hi ij
    have nj := roc_live w hi ij
    obtain ⟨x,first⟩ := bo_exists w mag (rc_null am_refl) hj
    obtain ⟨y,hy,kj⟩ := cd_mul w hk hj
    have hx := (biv_seen w first (fun _ _ _ _ _ hit => hit.1)).1
    rcases bsp_compare w hx (.inl hy) with le|lt
    · refine .inl ?_
      intro m u v hm bm mj read km
      rcases hs_row_cases w j m with jm|ne
      · obtain ⟨a,ha,xa⟩ := le
        exact ⟨a,ha,(ag_rows w ((bo_sum_data w mag).2.2 j m x u hj nj jm first read)
          am_refl (am_congr w kj km am_refl jm)).mp xa⟩
      exact cap m u v hm bm (bqh_back w ij mj (fun h => ne (am_rev h))) read km
    rcases bsp_compare w hb (.inl hj) with bj|jb
    · exact .inr ⟨j,x,y,hj,nj,bj,bo_inside w,first,kj,lt⟩
    exact .inl (fun _ _ _ _ bm mj _ _ => (read_no_back w jb (within_trans w bm mj)).elim)
  exact .inr ⟨m,x,y,hm,nm,bm,within_trans w mi ⟨e,count_one w,ij⟩,read,km,lt⟩

#print axioms bfr_band_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
