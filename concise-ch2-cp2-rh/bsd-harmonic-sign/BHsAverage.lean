import BHsArea
import BHsMean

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

/-- Read the same signed entries with the original reciprocal cut.
    A clearing through the endpoint suffices for this reading. -/
def BHsAverage (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (k v n : X) : Prop :=
  ∀ l a b x y, rc_count Q e o l → ¬ SameRow Q l o →
    BOTotal Q e o (BSpSlice Q e o G l) n a →
    am_mul Q e o k a x → am_mul Q e o v l b → am_mul Q e o b n y → Box Q e o x y

theorem bhs_average (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (all : BIvAll Q e o G j) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ b, rc_count Q e o b ∧
      ∀ N l h u v k, rc_count Q e o N → Within Q e o b N → BIvHarmonic Q e o N l h →
        rpow_at Q e o l j u → rpow_at Q e o h j v → am_mul Q e o u m k →
        ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n N →
          BHsAverage Q e o G k v n := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hd := rc_succ (count_one w) two
  have nd := ri_two_live w two
  obtain ⟨p,hp,four⟩ := cd_mul w hd hd
  obtain ⟨r,hr,dm⟩ := cd_mul w hd hm
  have nr := aq_live w dm nd nm
  obtain ⟨s,hs,pr⟩ := cd_mul w hp hr
  obtain ⟨B,hB,before⟩ := biv_original w data all r hr nr
  obtain ⟨C,hC,area⟩ := bhs_area w data all hs (aq_live w pr (aq_live w four nd nd) nr)
  obtain ⟨b,hb,both⟩ := bb_middle_after w hB hC
  refine ⟨b,hb,?_⟩
  intro N l h u v k hN bN full lu hv um n hn nz nN L₁ a c x y hL nL mean ka vL cn
  obtain ⟨BN,CN,_⟩ := both N bN
  have hu := bmo_count w full.1 lu
  obtain ⟨i,_,ur⟩ := cd_mul w hu hr
  obtain ⟨t,_,us⟩ := cd_mul w hu hs
  exact bhs_mean w data hn nz (bmo_count w full.2.2.1 hv) (count_mul w hu hm um)
    two four (packet_commute w um dm ur) (packet_commute w ur pr us)
    (fun g => before N l h u v i hN BN full lu hv ur n g hn nz nN)
    (fun L S V Z HL _ _ => area N l h u v t hN CN full lu hv us n hn nz nN L S V Z HL)
    hL nL mean ka vL cn

#print axioms BHsAverage
#print axioms bhs_average
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
