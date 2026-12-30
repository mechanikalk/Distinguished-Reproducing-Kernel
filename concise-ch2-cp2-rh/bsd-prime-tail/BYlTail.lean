import BYlLower
import BYlValue
import BYlRange
import BSmAbsolute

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

/-- A single cutoff at each endpoint for all precisions and all rows. -/
def BYlTail (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
    ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BYlAt Q e o G m n

theorem byl_tail (w : rw_marked Q e o f M D P) (data : BOData Q e o G) :
    BOThin Q e o G ↔ BYlTail Q e o G := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  constructor
  · intro thin m hm nm
    obtain ⟨j,hj,pm⟩ := cd_mul w hp hm
    have nj := aq_live w pm np nm
    obtain ⟨b,hb,late⟩ := thin j hj nj
    obtain ⟨d,hd,abs⟩ := bsm_absolute w data thin hj nj
    obtain ⟨c,hc,range⟩ := byl_range w hd
    obtain ⟨l,hl,first⟩ := bb_middle_after w hb hd
    obtain ⟨t,ht,both⟩ := bb_middle_after w hl hc
    refine ⟨t,ht,?_⟩
    intro n hn nn tn
    obtain ⟨ln,cn,_⟩ := both n tn
    obtain ⟨bn,dn,_⟩ := first n ln
    obtain ⟨r,cut⟩ := byl_choose w hn
    obtain ⟨hr,_,z,_,_,_,rr,nz,_⟩ := byl_cut w hn cut
    obtain ⟨_,_,dr⟩ := cd_mul w hd hr
    obtain ⟨u,y,part,mag,box⟩ := byl_packet w data hr rr hn nz
    obtain ⟨v,value,_⟩ := byl_value w data hn cut
    obtain ⟨x,full⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
    obtain ⟨s,_,sq⟩ := cd_mul w hn hn
    obtain ⟨a,jx,_⟩ := am_total w (cd_axis w hj) x
    obtain ⟨g,jy,_⟩ := am_total w (cd_axis w hj) y
    obtain ⟨k,ju,_⟩ := am_total w (cd_axis w hj) u
    have pay := abs r z n y g s hr (range n r _ hn cn cut dr).1 rr hn dn nz mag jy sq
    have hx : BEBox Q e o j e n x := ⟨a,s,s,jx,sq,am_one_left,late n x a s hn nn bn full jx sq⟩
    have hu : BEBox Q e o j e n u := ⟨k,s,s,ju,sq,am_one_left,be_extent w (bk_upper w pay)
      (bq_box_mul w (be_self w hj) box ju jy)⟩
    obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
    have whole := bo_signed w (bl_at_data w data (bfs_keep w (ba_ones w) (bqr_test w ht nt)) hn)
      ((bqr_weight w hr rr cover only nz).mpr part)
    obtain ⟨i,ui⟩ := (an_group w).reversible.onto u o
    have hv := whole_add w (bo_signed w (bo_sum_data w data) full)
      (whole_neg w whole ui) (ro_back w (value u x part full) ui)
    exact ⟨r,v,cut,value,be_reduce w hp np hm (count_one w) hn hv pm (am_one_right w (cd_axis w hp))
      (be_diff w hj (count_one w) (count_one w) hx hu (value u x part full) two)⟩
  intro tail
  apply (be_after w).mpr
  intro m hm nm
  obtain ⟨a,ha,pp⟩ := cd_mul w hp hp
  obtain ⟨j,hj,am⟩ := cd_mul w ha hm
  obtain ⟨b,hb,late⟩ := tail j hj (aq_live w am (aq_live w pp np np) nm)
  exact byl_limit w data hm two pp am hb late

#print axioms BYlTail
#print axioms byl_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
