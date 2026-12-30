import BRmReturn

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

/-- At n = pc + a the spacing scan lacks p − (a+1) copies of
    the first sum at c. Compare directly with the total at c. -/
theorem bor_balance (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hn : rc_count Q e o n) (div : CountDivision Q e o p n c a)
    (nc : ¬ SameRow Q c o) (atN : BKAt Q e o G n p v)
    (total : BOTotal Q e o G c u) (pu : am_mul Q e o p u x) :
    ∃ s t l y, rc_count Q e o s ∧ IntrinsicSum Q a e t ∧ IntrinsicSum Q s t p ∧
      BOScan Q e o G o c l ∧ am_mul Q e o s l y ∧ IntrinsicSum Q v y x := by
  obtain ⟨_,q,r,s,t,U,V,b,d,z,_,_,alt,rt,hs,st,_,now,prev,_,uz,sU,tV,bd⟩ :=
    bk_interpolate w data hp np hn atN
  obtain ⟨cq,ar⟩ := residue_unique w hp div alt
  have sums := bo_sum_data w data
  have uv := (bo_sum_data w sums).2.2 _ _ _ _ div.1 nc cq total now
  obtain ⟨l,first⟩ := sums.1 c div.1 nc
  have lz := sums.2.2 _ _ _ _ div.1 nc cq first prev
  obtain ⟨y,sl,_⟩ := am_total w (cd_axis w hs) l
  obtain ⟨k,sv,_⟩ := am_total w (cd_axis w hs) V
  have by' := ag_distrib w uz sU (am_move w sl am_refl lz am_refl) sv
  have kd := ad_right w (an_group w) st sv tV (am_move w pu am_refl uv am_refl)
  exact ⟨s,t,l,y,hs,(ag_rows w (am_rev ar) am_refl am_refl).mp rt,st,first,sl,
    bp_swap w by' kd bd⟩

/-- A single cutoff on the ordinate controls the difference at
    every spacing and every column. -/
theorem bor_error (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (small : BCrSmall Q e o G) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ c p a n v u x t z,
      rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c →
      rc_count Q e o p → ¬ SameRow Q p o → rc_count Q e o n →
      CountDivision Q e o p n c a → BKAt Q e o G n p v → BOTotal Q e o G c u →
      am_mul Q e o p u x → am_mul Q e o c c t → am_mul Q e o p t z →
      ∃ y g, IntrinsicSum Q v y x ∧ am_mul Q e o k y g ∧ Box Q e o g z := by
  obtain ⟨b,hb,all⟩ := small k hk nk
  refine ⟨b,hb,?_⟩
  intro c p a n v u x t z hc nc bc hp np hn div obs total pu cc pt
  obtain ⟨s,d,h,y,hs,ad,sd,first,sh,vy⟩ := bor_balance w data hp np hn div nc obs total pu
  obtain ⟨r,kh,_⟩ := am_total w (cd_axis w hk) h
  obtain ⟨g,ky,_⟩ := am_total w (cd_axis w hk) y
  have bound := all c h r t hc nc bc first kh cc
  have sp := be_extent w ⟨d,rc_succ div.2.1 ad,sd⟩ (be_self w hs)
  exact ⟨y,g,vy,ky,bq_box_mul w sp bound (packet_commute w kh sh ky) pt⟩

#print axioms bor_balance
#print axioms bor_error
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
