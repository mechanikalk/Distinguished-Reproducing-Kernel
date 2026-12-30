import BMoBudget
import BMoCost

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

/-- For either sign k of the magnification m, any sufficiently late
    violation k M(n) > n² forces an earlier positive reading with (j M(i))^K > c i^B
    for the opposite sign j. The requested separation r is arbitrary. -/
def BMoSwing (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∀ L K B, rc_count Q e o L → IntrinsicSum Q L e K → IntrinsicSum Q L K B →
  ∀ m c r, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o c → rc_count Q e o r →
    ∃ b, rc_count Q e o b ∧ ∀ n u s k j x,
      rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BOTotal Q e o F n u →
      am_mul Q e o n n s → (SameRow Q k m ∨ IntrinsicSum Q k m o) →
      IntrinsicSum Q k j o → am_mul Q e o k u x → Smaller Q e o s x → BMoHigh Q e o F r n j c K B

theorem bmo_swing (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (thin : BOThin Q e o (BODiv Q e o F)) : BMoSwing Q e o F := by
  intro L K B hL lk sum m c r hm nm hc hr
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  have hK := rc_succ hL lk
  obtain ⟨g,kg,hg⟩ := bmo_pow w hK hK
  obtain ⟨A,pA,hA⟩ := bmo_pow w hp hK
  obtain ⟨d',hd',gc⟩ := cd_mul w hg hc
  obtain ⟨d,hd,Ad⟩ := cd_mul w hA hd'
  obtain ⟨a,ha,pm⟩ := cd_mul w hp hm
  obtain ⟨t,ht,nt,cover,sparse⟩ := bds_sparse w hd hr
  have rough := bsp_rough_data w (ba_ones w) ht nt
  obtain ⟨q,hq,small⟩ := bds_filter w data thin ht nt a ha (aq_live w pm (ri_two_live w two) nm)
  obtain ⟨b,hb,after⟩ := bb_middle_after w ht hq
  refine ⟨b,hb,?_⟩
  intro n u s k j x hn nz bn total nn km kj ku large
  have hj : Whole Q e o j := by
    rcases km with eq|neg
    · exact .inr ⟨m,hm,(ag_rows w eq am_refl am_refl).mp kj⟩
    exact .inl (count_move w hm (grp.cancel neg kj am_refl))
  obtain ⟨tn,qn,_⟩ := after n bn
  obtain ⟨Q',nQ,hQ⟩ := bmo_pow w hn (count_add w hL hK sum)
  obtain ⟨h,hh,cQ⟩ := cd_mul w hc hQ
  obtain ⟨l,hl,gh⟩ := cd_mul w hg hh
  obtain ⟨z,cnt⟩ := bo_exists w rough (rc_null am_refl) hn
  have hz := (bds_mono w ht nt hn hn (bo_inside w) cnt cnt).1
  obtain ⟨L',_,dz⟩ := cd_mul w hd hz
  obtain ⟨V,_,zl⟩ := cd_mul w hz hl
  obtain ⟨v,rest⟩ := bo_exists w (bl_rest_data w data rough hn) (rc_null am_refl) hn
  obtain ⟨Z,jv,_⟩ := am_total w (am_star_axis w (whole_real w hj)) v
  rcases bmo_cost w data hj hc hL lk sum hr hn ht nt cover rest cnt nQ cQ kg gh jv zl with high|cost
  · exact high
  obtain ⟨Y,pZ,_⟩ := am_total w (cd_axis w hp) Z
  have Ys := bmo_budget w hL lk sum hp hn hz hc kg pA gc Ad dz
    (sparse n z L' hn tn cnt dz) nQ cQ gh zl cost pZ nn
  obtain ⟨T,read⟩ := bo_exists w (bo_sum_data w (bds_data w data rough)) (rc_null am_refl) hn
  have uv := bds_split w data rough (bsp_rough_one w ht nt (show BAOnes Q e e e from am_refl))
    hn nz total rest read
  obtain ⟨y,kT,_⟩ := am_total w (ad_axis w ku) T
  obtain ⟨B',py',_⟩ := am_total w (cd_axis w hp) y
  obtain ⟨A',aT,_⟩ := am_total w (cd_axis w ha) T
  have Bs := bds_orient w hm km pm hp kT py' aT (small n T A' s hn nz qn read aT nn)
  obtain ⟨X',px,_⟩ := am_total w (cd_axis w hp) x
  obtain ⟨S,ss⟩ := plus s s
  have XS := bds_harmonic_add w Bs Ys
    (ag_distrib w (bds_reverse w kj uv ku kT jv) py' pZ px) ss
  have hs := count_mul w hn hn nn
  obtain ⟨i,hi,_,si⟩ := id large
  exact (read_no_back w large (be_order w hp (ri_two_live w two) (count_add w hs hi si) hs
    px ((ri_double w two).mpr ss) XS)).elim

#print axioms BMoSwing
#print axioms bmo_swing
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
