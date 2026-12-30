import BYfCost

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- With the next divisor scan fading, a late excursion past the
    square forces an earlier excursion of the opposite sign.
    Both the separation and the requested size precede the cutoff. -/
def BYfSwing (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∀ m c r, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o c → rc_count Q e o r →
    ∃ b, rc_count Q e o b ∧ ∀ n u s k j x,
      rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BOTotal Q e o F n u →
      am_mul Q e o n n s → (SameRow Q k m ∨ IntrinsicSum Q k m o) →
      IntrinsicSum Q k j o → am_mul Q e o k u x → Smaller Q e o s x → BYfHigh Q e o F r n j c

theorem byf_swing (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (thin : BOThin Q e o (BODiv Q e o F)) : BYfSwing Q e o F := by
  intro m c r hm nm hc hr
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  obtain ⟨a,ha,pm⟩ := cd_mul w hp hm
  obtain ⟨t,ht,nt,_,sparse⟩ := bds_sparse w hc hr
  obtain ⟨b',tr⟩ := plus t r
  obtain ⟨h,hh,nh,all⟩ := count_common_multiple w (count_add w ht hr tr)
  have cut : BACovers Q e o t h :=
    fun i hi ni it => all i hi ni (within_trans w it ⟨r,hr,tr⟩)
  have cover : BACovers Q e o r h :=
    fun i hi ni ir => all i hi ni (within_trans w ir ⟨t,ht,an_swap w tr⟩)
  have rough := bsp_rough_data w (ba_ones w) hh nh
  obtain ⟨q,hq,small⟩ := bds_filter w data thin hh nh a ha (aq_live w pm (ri_two_live w two) nm)
  refine ⟨q,hq,?_⟩
  intro n u s k j x hn nz qn total nn km kj ku large
  have hj : Whole Q e o j := by
    rcases km with eq|neg
    · exact .inr ⟨m,hm,(ag_rows w eq am_refl am_refl).mp kj⟩
    exact .inl (count_move w hm (grp.cancel neg kj am_refl))
  obtain ⟨v,rest⟩ := bo_exists w (bl_rest_data w data rough hn) (rc_null am_refl) hn
  obtain ⟨Z,jv,_⟩ := am_total w (am_star_axis w (whole_real w hj)) v
  obtain ⟨Y,pZ,_⟩ := am_total w (cd_axis w hp) Z
  obtain ⟨J',pj,_⟩ := am_total w (cd_axis w hp) j
  rcases byf_cost w data hj hc hr hn nn ht nt hh nh cover cut sparse nz two rest pj
      (am_compose w pj jv pZ) with high|Ys
  · exact high
  obtain ⟨T,read⟩ := bo_exists w (bo_sum_data w (bds_data w data rough)) (rc_null am_refl) hn
  have uv := bds_split w data rough (bsp_rough_one w hh nh (show BAOnes Q e e e from am_refl))
    hn nz total rest read
  obtain ⟨y,kT,_⟩ := am_total w (ad_axis w ku) T
  obtain ⟨B,py',_⟩ := am_total w (cd_axis w hp) y
  obtain ⟨A,aT,_⟩ := am_total w (cd_axis w ha) T
  have Bs := bds_orient w hm km pm hp kT py' aT (small n T A s hn nz qn read aT nn)
  obtain ⟨X',px,_⟩ := am_total w (cd_axis w hp) x
  obtain ⟨S,ss⟩ := plus s s
  have XS := bds_harmonic_add w Bs Ys
    (ag_distrib w (bds_reverse w kj uv ku kT jv) py' pZ px) ss
  have hs := count_mul w hn hn nn
  obtain ⟨i,hi,_,si⟩ := id large
  exact (read_no_back w large (be_order w hp (ri_two_live w two) (count_add w hs hi si) hs
    px ((ri_double w two).mpr ss) XS)).elim

#print axioms BYfSwing
#print axioms byf_swing
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
