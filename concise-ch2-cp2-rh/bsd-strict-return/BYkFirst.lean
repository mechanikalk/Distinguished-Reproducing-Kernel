import BCrStart
import BMagShift
import BSmPacket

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

/-- The first signed sum meets the square test at every actual depth. -/
theorem byk_first (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) : BCrSmall Q e o G := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  intro m hm nm
  obtain ⟨b,hb,late⟩ := bmag_small w hA hB mask nh path m hm nm
  refine ⟨b,hb,?_⟩
  intro n x y z hn nn bn read mx sq
  obtain ⟨a,mag,box⟩ := bsm_size w data read
  obtain ⟨v,ma,_⟩ := am_total w (cd_axis w hm) a
  exact be_extent w (bk_upper w (late n a v z hn nn bn mag ma sq))
    (bq_box_mul w (be_self w hm) box mx ma)

/-- Take one adjacent difference of the first sums. -/
theorem byk_term (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (small : BCrSmall Q e o G) :
    ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
      ∀ n u v r, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
        G n u → am_mul Q e o m u v → am_mul Q e o n n r → Box Q e o v r := by
  intro m hm nm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨j,hj,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  obtain ⟨b,hb,late⟩ := small j hj (aq_live w pm (ri_two_live w two) nm)
  obtain ⟨c,bc⟩ := plus b e
  obtain ⟨d,hd,after⟩ := bb_middle_after w hb (rc_succ hb bc)
  refine ⟨d,hd,?_⟩
  intro n u v r hn nn dn scan mu sq
  obtain ⟨bn,cn,ne⟩ := after n dn
  obtain ⟨a,ha,an⟩ := (rc_cases hn).resolve_left nn
  have na : ¬ SameRow Q a o :=
    fun ao => ne (am_rev ((rc_add_zero w ao).mp (an_swap w an)))
  obtain ⟨x,prev⟩ := bo_exists w data (rc_null am_refl) ha
  obtain ⟨y,xu⟩ := plus x u
  have now : BOScan Q e o G o n y :=
    bo_next ha prev an (.inl ⟨cd_zero w hn am_refl,u,scan,xu⟩)
  obtain ⟨s,_,aa⟩ := cd_mul w ha ha
  obtain ⟨l,jx,_⟩ := am_total w (cd_axis w hj) x
  obtain ⟨k,jy,_⟩ := am_total w (cd_axis w hj) y
  obtain ⟨z,ju,_⟩ := am_total w (cd_axis w hj) u
  have left := be_extent w (be_both w ha hn ⟨e,count_one w,an⟩ aa sq)
    (late a x l s ha na (be_skip w bc an cn) prev jx aa)
  have right := late n y k r hn nn bn now jy sq
  exact bb_middle_half w two hm pm (data.2.1 n u hn nn scan) (count_mul w hn hn sq)
    mu ju (fun _ rr => bq_box_diff w right left (ag_distrib w (an_swap w xu) ju jx jy) rr)

#print axioms byk_first
#print axioms byk_term
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
