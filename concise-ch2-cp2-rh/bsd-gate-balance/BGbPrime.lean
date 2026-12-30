import BGeReturn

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

/-- The saving on the prime coefficient leaves at least the prime
    itself in the scaled projective count, off one finite support. -/
theorem bgb_prime (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) :
    ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
      BVOutside Q e o (fun p => ∀ N x, ¬ CountDvd Q e o p h →
        BUCount Q e o A B p N → am_mul Q e o s N x → Within Q e o p x) := by
  obtain ⟨d,s,hd,_,ds,save⟩ := bcv_saving w hA hB mask nh
  have hs := rc_succ hd ds
  refine ⟨s,hs,roc_live w hd ds,bv_map save ?_⟩
  intro p hp gain N x keep read sx
  have hN : rc_count Q e o N := by
    obtain ⟨_,_,_,_,scan,ae⟩ := read
    exact rc_succ (count_read_counts w scan).2.1 ae
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨i,ep⟩ := plus e p
  obtain ⟨u,pu,Nu⟩ := bu_prime w hp hN read keep ep
  obtain ⟨z,su,_⟩ := am_total w (cd_axis w hs) u
  obtain ⟨l,_,dp⟩ := cd_mul w hd hp.1
  obtain ⟨c,hc,zc⟩ := bk_upper w (gain p u z l hp.1 hp.2.1 (cd_self w hp.1) pu su dp)
  obtain ⟨b,_,sp⟩ := cd_mul w hs hp.1
  obtain ⟨k,_,si⟩ := cd_mul w hs (count_add w (count_one w) hp.1 ep)
  have lp := ad_right w grp ds dp am_one_left sp
  have bs := an_swap w (ag_distrib w ep (am_one_right w (cd_axis w hs)) sp si)
  obtain ⟨q,cp⟩ := plus c p
  obtain ⟨r,qs⟩ := plus q s
  have zr := az_rotate w (az_rotate w zc cp lp) qs bs
  have rx := grp.cancel zr (an_swap w (ag_distrib w Nu sx su si)) am_refl
  exact within_trans w ⟨c,hc,an_swap w cp⟩ ⟨s,hs,(ag_rows w am_refl am_refl rx).mp qs⟩

#print axioms bgb_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
