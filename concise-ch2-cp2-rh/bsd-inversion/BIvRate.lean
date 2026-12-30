import BIvHarmonic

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

/-- With j positive we can test every earlier endpoint in one go.
    Both powers use the same index j and the same clearing of the
    harmonic sum, chosen at the upper endpoint N. -/
def BIvRate (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (j : X) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b, rc_count Q e o b ∧
      ∀ N l h u v k, rc_count Q e o N → Within Q e o b N → BIvHarmonic Q e o N l h →
        rpow_at Q e o l j u → rpow_at Q e o h j v → am_mul Q e o u m k →
        ∀ n y, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n N →
          BOTotal Q e o F n y → BEBox Q e o k v n y

/-- The cutoff precedes every choice of excluded primes and outer spacing.
    These restrictions act solely on the spacings of a single pass. -/
def BIvAll (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (j : X) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b, rc_count Q e o b ∧
      ∀ N l h u v k, rc_count Q e o N → Within Q e o b N → BIvHarmonic Q e o N l h →
        rpow_at Q e o l j u → rpow_at Q e o h j v → am_mul Q e o u m k →
        ∀ n y, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n N →
          ∀ t d, rc_count Q e o t → ¬ SameRow Q t o → rc_count Q e o d → ¬ SameRow Q d o →
            BKAt Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) n d y →
              BEBox Q e o k v n y

/-- At a covering count the only surviving spacing is the unit. -/
theorem biv_original (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (all : BIvAll Q e o F j) : BIvRate Q e o F j := by
  intro m hm nm
  obtain ⟨b,hb,bnd⟩ := all m hm nm
  refine ⟨b,hb,?_⟩
  intro N l h u v k hN bN full lu hv um n y hn nn lim hit
  obtain ⟨t,ht,nt,cover⟩ := count_common_multiple w hn
  obtain ⟨a,read,ay⟩ := biv_end w data ht nt hn nn cover hit
  obtain ⟨x,s,z,ka,sq,vs,box⟩ :=
    bnd N l h u v k hN bN full lu hv um n a hn nn lim t e ht nt (count_one w) (am_one_live w) read
  exact ⟨x,s,z,am_move w ka am_refl ay am_refl,sq,vs,box⟩

/-- One successful pass pays for the early exceptions by doubling
    the test magnification before choosing its cutoff. -/
theorem biv_first (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (thin : BOThin Q e o (BODiv Q e o F)) (je : SameRow Q j e) : BIvAll Q e o F j := by
  intro m hm nm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨a,mm⟩ := plus m m
  have ha := count_add w hm hm mm
  have na := aq_live w ((ri_double w two).mpr mm) (ri_two_live w two) nm
  obtain ⟨d,hd,late⟩ := (be_after w).mp thin a ha na
  obtain ⟨c,hc,early⟩ := bcr_finite w (bo_sum_data w (bo_repeat_data w data)) ha hd
  obtain ⟨b,hb,big⟩ := biv_late w hc
  refine ⟨b,hb,?_⟩
  intro N l h u v k hN bN full lu hv um n y hn nn lim t' d' ht' nt' hd' nd' hit
  have hl := full.1
  have hh := full.2.2.1
  have ul := rpow_congr w lu (rpow_one w (cd_axis w hl)) am_refl je
  have vh := rpow_congr w hv (rpow_one w (cd_axis w hh)) am_refl je
  have lm := am_move w um ul am_refl am_refl
  have hk := count_mul w hl hm lm
  have hv' := count_move w hh (am_rev vh)
  obtain ⟨z,_,lc⟩ := cd_mul w hl hc
  have zh := big N l h z hN bN full lc
  obtain ⟨r,⟨_,_,hr,H,aux,rule,scan⟩,rh⟩ := biv_prefix w hn hN lim full
  obtain ⟨s,rz⟩ := plus r z
  obtain ⟨t,vv⟩ := plus v v
  obtain ⟨g,kk⟩ := plus k k
  obtain ⟨L,_,lA⟩ := cd_mul w hl ha
  have la := am_move w lA am_refl am_refl ((an_group w).single (ag_distrib w mm lm lm lA) kk)
  have lg := (ri_double w two).mpr kk
  have test : ∀ i x, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      BOTotal Q e o (BODiv Q e o F) i x → BEBox Q e o a e i x ∨
        ∀ Y, am_mul Q e o a x Y → Box Q e o Y c := by
    intro i x hi ni _ read
    obtain ⟨j,hj,id'|di⟩ := rc_distance w hi hd
    · exact .inr (fun Y => early i x Y hi ⟨j,hj,id'⟩ read)
    exact .inl (late i x hi ni ⟨j,hj,di⟩ read)
  have box := biv_budget w data aux hn nn hl ha (count_one w) hc rule scan test
    la (am_one_right w (cd_axis w hr)) lc rz ht' nt' hd' nd' hit
  have h_v : Within Q e o h v := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev vh)⟩
  have st := bds_harmonic_add w (within_trans w rh h_v) (within_trans w zh h_v) rz vv
  exact be_reduce w (rc_succ (count_one w) two) (ri_two_live w two) hk hv' hn
    ((bk_at_data w (bds_data w (bsp_rough_data w (ba_ones w) ht' nt') data) hn).2.1
      d' y hd' nd' hit)
    lg ((ri_double w two).mpr vv) (be_more w hn st box)

#print axioms BIvRate
#print axioms BIvAll
#print axioms biv_original
#print axioms biv_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
