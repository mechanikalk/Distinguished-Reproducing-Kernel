import BYnRead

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

/-- Keep all marked directions and the divisor row fixed. For either
    orientation, one unmodified marked reading at a prime with p³ ≤ n suffices. -/
def BYnMarked (Q : X → X → Prop) (e o A B h i t : X) (C : X → Prop) (F G : X → X → Prop) : Prop :=
  ∀ l, rc_count Q e o l → ¬ SameRow Q l o → ∃ b, rc_count Q e o b ∧
    ∀ n z, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      (SameRow Q z l ∨ IntrinsicSum Q z l o) →
      ∃ p r u y v g, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ Within Q e o p n ∧
        am_mul Q e o p p r ∧ am_mul Q e o r p u ∧ Within Q e o u n ∧
        BPySteps Q e o A B h p i C F G ∧ BMvRead Q e o A B p i F G n y ∧
        am_mul Q e o z y v ∧ am_mul Q e o n n g ∧ Within Q e o v g

theorem byn_marked (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (gap : BRcGap Q e o A B h d s t)
    (runs : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t → BPySteps Q e o A B h p i C F G)
    (side : BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYnSide Q e o (BUCoeff Q e o A B h) G i t) :
    BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYnMarked Q e o A B h i t C F G := by
  constructor
  · intro fade l hl nl
    obtain ⟨p,hp,pt,_⟩ := bce_prime w ht nt (count_one w)
    have steps := runs p hp pt
    have hh := ((bu_mask w hA hB).2 h mask).1
    obtain ⟨hi,_⟩ := bo_layer w (bu_reading w hA hB mask).1 (bpy_chain w hA hB mask nh steps).2
    obtain ⟨g,hg,ph⟩ := cd_mul w hp.1 hh
    obtain ⟨H,right⟩ := bo_supply (F:=BUCoeff Q e o A B g) hi
    have out := (bo_layer w (bu_data w (bu_law w hA hB hg)) right).2
    have thin := (be_omit w hA hB mask hp.1 hp.2.1 ph right).mp fade
    obtain ⟨b,hb,late⟩ := (be_after w).mp thin l hl nl
    obtain ⟨r,hr,pp⟩ := cd_mul w hp.1 hp.1
    obtain ⟨u,hu,rp⟩ := cd_mul w hr hp.1
    obtain ⟨a,ha,first⟩ := bb_middle_after w hb hp.1
    obtain ⟨c,hc,last⟩ := bb_middle_after w ha hu
    refine ⟨c,hc,?_⟩
    intro n z hn nn cn sign
    obtain ⟨an,un,_⟩ := last n cn
    obtain ⟨bn,pn,_⟩ := first n an
    obtain ⟨y,obs⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
    have box : Box Q e o z l := by
      rcases sign with eq|neg
      · exact ⟨l,hl,bo_inside w,.inl eq⟩
      exact ⟨l,hl,bo_inside w,.inr (an_swap w neg)⟩
    obtain ⟨v,zy,_⟩ := am_total w (bx_box_axis w box) y
    obtain ⟨x,_,sq⟩ := cd_mul w hn hn
    exact ⟨p,r,u,y,v,x,hp,pt,pn,pp,rp,un,steps,
      (bmv_read w hA hB mask nh hp (gap p hp pt).1 steps ph right hn nn).mpr obs,
      zy,sq,
      byn_bound w sign (late n y hn nn bn obs) zy sq am_one_left⟩
  intro marked
  apply side.mpr
  intro l hl nl
  obtain ⟨b,hb,late⟩ := marked l hl nl
  refine ⟨b,hb,?_⟩
  intro n a z hn nn bn _ sign
  obtain ⟨p,r,u,y,v,g,hp,pt,pn,pp,rp,un,steps,read,zy,sq,ok⟩ :=
    late n z hn nn bn sign
  obtain ⟨I,y',path,obs,same⟩ := byn_read w hA hB mask nh hp (gap p hp pt).1 steps hn nn read
  have prod := (brc_power w hp pt (rpow_one w (cd_axis w hp.1))).2 (am_one_live w)
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 (bpy_chain w hA hB mask nh steps).2
  exact ⟨e,p,I,y',o,y,v,g,prod,am_one_live w,pn,.inl ⟨r,u,pp,rp,un⟩,path,obs,
    bym_zero w data hi hn,(ag_rows w am_refl am_refl (am_rev same)).mp
      ((rc_add_zero w am_refl).mpr am_refl),zy,sq,ok⟩

#print axioms BYnMarked
#print axioms byn_marked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
