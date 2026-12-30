import RHWindowBand

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ δ μ ν ξ η ρ σ : X}

/-- The interval determined by n+1 and 2b has endpoints
    (b−1)² and (b+1)². The displayed sums fix their scale. -/
theorem window_ends (w : rw_marked Q e o f M D P)
    (pb : ro_positive Q e o b) (bb : am_mul Q e o b b n)
    (dbl : IntrinsicSum Q b b l) (ne : IntrinsicSum Q n e v)
    (ea : IntrinsicSum Q e a b) (aa : am_mul Q e o a a g)
    (by' : IntrinsicSum Q b e y) (yy : am_mul Q e o y y h) :
    IntrinsicSum Q g l v ∧ IntrinsicSum Q v l h := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have sb := ro_self w pb.1
  have one := am_one_right w (ad_axis w bb)
  have unit : NormAt Q e o e e := ⟨e,am_star_one,am_one_left⟩
  have na : NormAt Q e o a g := ⟨a,ro_difference w am_star_one sb ea,aa⟩
  have ny : NormAt Q e o y h := ⟨y,ap_star_add w sb am_star_one by' by',yy⟩
  have lg := powers_center w pb bb am_star_one am_one_left ea na one one dbl ne
  obtain ⟨_,vv⟩ := total v v
  obtain ⟨_,vl⟩ := total v l
  have hg := interval_parallelogram w ⟨b,sb,bb⟩ unit by' ea ny na ne vv
  have same := group.cancel (an_swap w (defect_assoc w vl lg vv)) (an_swap w hg) am_refl
  exact ⟨an_swap w lg,(ag_rows w am_refl am_refl same).mp vl⟩

/-- Construct all endpoint data from the prime itself. -/
theorem window_frame (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) :
    ∃ b l v g h x y, ro_positive Q e o b ∧ am_mul Q e o b b n ∧
      IntrinsicSum Q b b l ∧ IntrinsicSum Q n e v ∧
      IntrinsicSum Q g l v ∧ IntrinsicSum Q v l h ∧
      IntrinsicSum Q e x b ∧ am_mul Q e o x x g ∧
      IntrinsicSum Q b e y ∧ am_mul Q e o y y h := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨_,b,pb,bb⟩ := powers_norm w hi hp pn
  obtain ⟨l,dbl⟩ := total b b
  obtain ⟨v,ne⟩ := total n e
  obtain ⟨x,ex⟩ := group.reversible.onto e b
  obtain ⟨y,ry,by',_⟩ := ah_sum w (ad_axis w bb) am_unit
  obtain ⟨g,xx,_⟩ := am_total w (az_diff_axis w am_unit (ad_axis w bb) ex) x
  obtain ⟨h,yy,_⟩ := am_total w ry y
  obtain ⟨low,high⟩ := window_ends w pb bb dbl ne ex xx by' yy
  exact ⟨b,l,v,g,h,x,y,pb,bb,dbl,ne,low,high,ex,xx,by',yy⟩

theorem window_trans (w : rw_marked Q e o f M D P)
    (ab : WindowLe Q e o a b) (bc : WindowLe Q e o b c) : WindowLe Q e o a c := by
  obtain ⟨x,px,ax⟩ := ab
  obtain ⟨y,py,by'⟩ := bc
  obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  exact ⟨z,ro_add w px py xy,az_rotate w ax xy by'⟩

#print axioms window_ends
#print axioms window_frame
#print axioms window_trans
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
