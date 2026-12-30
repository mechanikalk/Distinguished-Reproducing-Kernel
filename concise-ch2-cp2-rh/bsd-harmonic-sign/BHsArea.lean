import BHsMass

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

/-- Signed sum of the actual double totals through n, with the same
    three-factor clearing as in BCnPart. The multiplier and radius
    are supplied by the two sides of a common harmonic reading. -/
def BHsArea (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (k v n : X) : Prop :=
  ∀ l s x y, rc_count Q e o l → BOScan Q e o (BCnPart Q e o G l) o n s →
    am_mul Q e o k s x → am_mul Q e o v l y → Box Q e o x y

/-- Later fading controls the signed sum uniformly over the prefix.
    Merely summing the absolute estimates from inversion would cost
    one additional harmonic factor. -/
theorem bhs_area (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (all : BIvAll Q e o G j) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ b, rc_count Q e o b ∧
      ∀ N l h u v k, rc_count Q e o N → Within Q e o b N → BIvHarmonic Q e o N l h →
        rpow_at Q e o l j u → rpow_at Q e o h j v → am_mul Q e o u m k →
        ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n N →
          BHsArea Q e o G k v n := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨f₁,three⟩ := plus d e
  have hd := rc_succ (count_one w) two
  have nd := ri_two_live w two
  obtain ⟨p,hp,four⟩ := cd_mul w hd hd
  have np := aq_live w four nd nd
  obtain ⟨a,ha,twelve⟩ := cd_mul w hp (rc_succ hd three)
  obtain ⟨r,hr,am⟩ := cd_mul w ha hm
  have nr := aq_live w am (aq_live w twelve np (roc_live w hd three)) nm
  obtain ⟨s,hs,pr⟩ := cd_mul w hp hr
  obtain ⟨B,hB,before⟩ := biv_original w data all s hs (aq_live w pr np nr)
  obtain ⟨C,hC,after⟩ := bhs_next w data all r hr nr
  obtain ⟨b,hb,both⟩ := bb_middle_after w hB hC
  refine ⟨b,hb,?_⟩
  intro N l h u v k hN bN full lu hv um n hn nz nN L₁ S₁ x y hL mass kS vL
  obtain ⟨BN,CN,_⟩ := both N bN
  have hu := bmo_count w full.1 lu
  obtain ⟨i,_,ur⟩ := cd_mul w hu hr
  obtain ⟨t,_,us⟩ := cd_mul w hu hs
  refine bhs_mass w data hn nz (bmo_count w full.2.2.1 hv) (count_mul w hu hm um)
    two three four twelve (packet_commute w um am ur) (packet_commute w ur pr us)
    ?_ ?_ hL mass kS vL
  · exact fun D g hD nD lim =>
      before N l h u v t hN BN full lu hv us D g hD nD (within_trans w lim nN)
  exact fun D g hD nD lim =>
    after N l h u v i hN CN full lu hv ur D g hD nD (within_trans w lim nN)

#print axioms BHsArea
#print axioms bhs_area
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
