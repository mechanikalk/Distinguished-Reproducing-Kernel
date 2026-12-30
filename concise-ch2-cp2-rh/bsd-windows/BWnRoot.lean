import BWnBase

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

/-- Search downward from any count whose square covers n. -/
theorem bwn_root (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) : ∃ r, BWnRoot Q e o n r := by
  have ho : rc_count Q e o o := rc_null am_refl
  obtain ⟨v,_,nn⟩ := cd_mul w hn hn
  refine rc_induct hn (fun j => ∀ v, am_mul Q e o j j v → Within Q e o n v →
    ∃ r, BWnRoot Q e o n r) ?_ ?_ v nn (count_square_bound w hn nn)
  · intro j jo v jj nv
    have vo := (am_zero w jj).mpr (.inr jo)
    refine ⟨o,ho,⟨o,am_zero_right w (cd_axis w ho),
      ⟨n,hn,((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1⟩⟩,?_⟩
    intro k q hk kk qn
    exact within_trans w (count_square_bound w hk kk) (within_trans w qn
      (within_trans w nv ⟨o,ho,(rc_add_zero w am_refl).mpr vo⟩))
  intro i j hi prev ij v jj nv
  obtain ⟨s,hs,ii⟩ := cd_mul w hi hi
  rcases bds_bound w (.inl hs) hn with ns|sn
  · exact prev s ii (by obtain ⟨a,ha,_,na⟩ := ns; exact ⟨a,ha,na⟩)
  rcases bds_bound w (.inl (count_mul w (rc_succ hi ij) (rc_succ hi ij) jj)) hn with lt|vn
  · refine ⟨i,hi,⟨s,ii,sn⟩,?_⟩
    intro k q hk kk qn
    exact (bds_bound w (.inl hk) hi).resolve_left (fun ik => read_no_back w lt
      (within_trans w (be_both w (rc_succ hi ij) hk (bcv_less w ik ij) jj kk) qn))
  refine ⟨j,rc_succ hi ij,⟨v,jj,vn⟩,?_⟩
  intro k q hk kk qn
  rcases bds_bound w (.inl hk) (rc_succ hi ij) with jk|kj
  · obtain ⟨a,ha,na,ja⟩ := jk
    obtain ⟨t,_,jt⟩ := cd_mul w (rc_succ hi ij) ha
    have nj := roc_live w hi ij
    obtain ⟨u,_,jk'⟩ := cd_mul w (rc_succ hi ij) hk
    have vu : Smaller Q e o v u := ⟨t,count_mul w (rc_succ hi ij) ha jt,
      aq_live w jt nj na,ag_distrib w ja jj jt jk'⟩
    exact (read_no_back w vu (within_trans w (be_mono w hk ⟨a,ha,ja⟩
      (aq_comm w jk' (cd_axis w hk)) kk) (within_trans w qn nv))).elim
  exact kj

theorem bwn_root_mono (w : rw_marked Q e o f M D P)
    (a : BWnRoot Q e o n r) (b : BWnRoot Q e o m s) (nm : Within Q e o n m) :
    Within Q e o r s := by
  obtain ⟨q,rr,qn⟩ := a.2.1
  exact b.2.2 r q a.1 rr (within_trans w qn nm)

/-- The choice of a quotient and its square root contributes no
    ambiguity to the cost of a spacing. -/
theorem bwn_cost_data (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) : BOData Q e o (BWnCost Q e o n) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi ni
    obtain ⟨q,t,div⟩ := residue_exists w hn hi ni
    obtain ⟨r,root⟩ := bwn_root w div.1
    obtain ⟨a,_,qr⟩ := cd_mul w div.1 root.1
    exact ⟨a,q,r,t,div,root,qr⟩
  · rintro _ _ _ _ ⟨_,_,_,div,root,qr⟩
    exact .inl (count_mul w div.1 root.1 qr)
  rintro i j a b hi _ ij ⟨q,r,t,div,root,qr⟩ ⟨l,s,u,⟨hl,hu,⟨c,hc,nc,uc⟩,g,jl,gu⟩,other,ls⟩
  have ql := (residue_unique w hi div
    ⟨hl,hu,⟨c,hc,nc,(ag_rows w am_refl am_refl (am_rev ij)).mp uc⟩,g,
      am_move w jl (am_rev ij) am_refl am_refl,gu⟩).1
  have rs := bwn_root_mono w root other ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ql⟩
  have sr := bwn_root_mono w other root ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ql)⟩
  exact am_congr w qr ls ql (count_bound_antisymm w rs sr)

#print axioms bwn_root
#print axioms bwn_root_mono
#print axioms bwn_cost_data
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
