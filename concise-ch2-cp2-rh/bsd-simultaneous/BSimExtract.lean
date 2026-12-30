import BSimMask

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- If both third positions can be cleared, the observed horizontal
    coincidence forces r to divide the fixed mask after clearing. -/
theorem bsim_pair (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hr : rc_count Q e o r)
    (pt : BUPoint Q e o A B x y) (other : BUPoint Q e o A B u v)
    (ne : ¬ SameRow Q x u) (cx : BPoClear Q e o n x) (cu : BPoClear Q e o n u)
    (xg : IntrinsicSum Q x g u) (mg : BPoMultiple Q e o n r g) :
    (∃ z, BULine Q e o A B x u z ∧ BPoAt Q e o n n z) ∨ BPoMultiple Q e o n r h := by
  have rx := zr_axis w pt.1
  obtain ⟨t,form⟩ := bcu_quot w rx rx A
  obtain ⟨s,yy⟩ := (an_group w).reversible.toProbeSum.total y y
  rcases bpo_pair_test w prime hA hB hr pt other ne cx cu xg mg form yy with pole|⟨mt,mu⟩
  · exact .inl pole
  obtain ⟨a,l,b,c,xx,xl,xb,ba,cA⟩ := form
  have aa := ag_distrib w xl xx xx xb
  have cy := bpo_pair_ordinate w prime hA hB pt cx
  exact .inr (bsim_mask w prime hA hB mask pt cx cy xx aa ba cA mt yy mu hr)

/-- The original count h times any prime n gives a scale at which
    clearing the mask would force a cleared inverse of n. Hence the
    list supplies a pole at n, directly or on a chord. -/
theorem bsim_extract (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hn : am_mul Q e o h n r)
    (rs : IntrinsicSum Q r e s) (list : BVList Q e o A B s F) :
    BPoFound Q e o A B n F := by
  rcases bpo_choose w prime list with hit|⟨d,hd,od,all⟩
  · exact .inl hit
  have hh := ((bu_mask w hA hB).2 h mask).1
  have hr := count_mul w hh prime.1 hn
  obtain ⟨x,y,u,v,g,a,xy,uv,ne,xg,dg,ra⟩ := bpo_crowd w hr (aq_live w hn nh prime.2.1) rs list hd all
  obtain ⟨b,dx,hb⟩ := all x y xy
  obtain ⟨c,du,hc⟩ := all u v uv
  have pair := bsim_pair w prime hA hB mask hr (bpo_member w list xy) (bpo_member w list uv)
    ne ⟨d,b,hd,od,dx,hb⟩ ⟨d,c,hd,od,du,hc⟩ xg (bpo_convert w prime hd od dg ra)
  obtain ⟨z,line,hit⟩ := pair.resolve_right (bpo_miss w prime hh nh hn)
  exact .inr ⟨x,y,u,v,z,xy,uv,ne,line,hit⟩

#print axioms bsim_pair
#print axioms bsim_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
