import BMdFamily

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

/-- For the square supplied by the paired readings, the quadratic
    and relative comparisons both hold without assuming fading.
    Choose both multipliers before choosing a layer. -/
theorem bmd_band (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hE : rc_count Q e o E) (hp : CountPrime Q e o p)
    (band : BPyBand Q e o (BUCoeff Q e o A B h) E p) :
    ∃ u v, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o v ∧ ¬ SameRow Q v o ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → Within Q e o i E →
        BClOften Q e o G u v := by
  obtain ⟨d,_,r,l,q,v,pp,_,two,td,dd,dq,hv,nv,flips,_⟩ := band
  have hd := count_mul w hp.1 hp.1 pp
  have nd := aq_live w pp hp.2.1 hp.2.1
  have hr := rc_succ (count_one w) two
  have nr := ri_two_live w two
  have hl := count_mul w hr hd td
  have nl := aq_live w td nr nd
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨s,hs,ns,all⟩ := bmd_family w hA hB mask nh hh nh hE
  obtain ⟨j,hj,four⟩ := cd_mul w hr hr
  obtain ⟨g,hg,js⟩ := cd_mul w hj hs
  obtain ⟨k,hk,jg⟩ := cd_mul w hj hg
  have nj := aq_live w four nr nr
  have nk := aq_live w jg nj (aq_live w js nj ns)
  obtain ⟨u,hu,qk⟩ := cd_mul w (count_mul w hl hl dd) hk
  refine ⟨u,v,hu,aq_live w qk (aq_live w dd nl nl) nk,hv,nv,?_⟩
  intro i G path iE b hb
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨a,x,y,ha,na,ba,first,kx,ay⟩ := bcl_witness w (bmag_size_data w data)
    (fun _ _ _ _ hit => hit.1) hs ns (all i G path iE).1 two four js jg hb
  exact bcl_late w data (bmag_small w hA hB mask nh path)
    hd nd (flips i G path iE).1 two td dd dq hk nk qk ha na ba first kx ay

#print axioms bmd_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
