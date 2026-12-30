import BGeRel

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

/-- Scaling the four entries preserves their column relation, with
    the same prime and the same trace. -/
theorem bge_lift_value (w : rw_marked Q e o f M D P)
    (step : BEEq Q e o p t x y z d)
    (ux : am_mul Q e o u x a) (uy : am_mul Q e o u y b)
    (uz : am_mul Q e o u z c) (ud : am_mul Q e o u d k) :
    BEEq Q e o p t a b c k := by
  obtain ⟨l,r,s,pz,ty,xl,dr⟩ := step
  have ru := ad_axis w ux
  obtain ⟨i,ul,_⟩ := am_total w ru l
  obtain ⟨j,ur,_⟩ := am_total w ru r
  obtain ⟨m,us,_⟩ := am_total w ru s
  exact ⟨i,j,m,packet_commute w uz pz ul,packet_commute w uy ty ur,
    ag_distrib w xl ux ul us,ag_distrib w dr ud ur us⟩

/-- Express the cleared difference as a sum using one fixed opposite
    for the second multiplier. -/
theorem bge_lift_point (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) (va : IntrinsicSum Q v a o)
    (df : BOData Q e o F) (dg : BOData Q e o G) (rel : BGeRel Q e o u v F G H)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (nz : H n z) :
    ∃ x y i j, F n x ∧ G n y ∧ am_mul Q e o u x i ∧ am_mul Q e o a y j ∧
      IntrinsicSum Q i j z := by
  obtain ⟨x,nx⟩ := df.1 n hn nn
  obtain ⟨y,ny⟩ := dg.1 n hn nn
  obtain ⟨i,ux,_⟩ := am_total w (cd_axis w hu) x
  obtain ⟨k,vy,_⟩ := am_total w (cd_axis w hv) y
  obtain ⟨j,ay,_⟩ := am_total w (am_star_axis w (whole_real w (whole_neg w (.inl hv) va))) y
  exact ⟨x,y,i,j,nx,ny,ux,ay,ro_back w (rel n x y z i k hn nn nx ny nz ux vy)
    (ad_right w (an_group w) va vy ay am_zero_left)⟩

/-- The same two column corrections act on the original rows and
    on their cleared difference. Both strides retain the multipliers. -/
theorem bge_filter (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (df : BOData Q e o F) (dg : BOData Q e o G) (dh : BOData Q e o H)
    (dr : BOData Q e o R) (ds : BOData Q e o S)
    (a : BGeRel Q e o u v F G H) (b : BGeRel Q e o u v R S T)
    (fr : BEFilter Q e o p t F R) (gs : BEFilter Q e o p t G S) :
    BEFilter Q e o p t H T := by
  have sf := bk_stride w df hp.1 hp.2.1
  have sg := bk_stride w dg hp.1 hp.2.1
  have sh := bk_stride w dh hp.1 hp.2.1
  have first := bge_stride w df dg dh hp a
  have second := bge_stride w sf sg sh hp first
  obtain ⟨r,vr,_⟩ := (an_group w).inverse v
  intro n x y z d hn nn nx ny nz nd
  obtain ⟨f₁,g₁,_,_,nf,ng,uf,rg,fx⟩ := bge_lift_point w hu hv vr df dg a hn nn nx
  obtain ⟨f₂,g₂,_,_,nf₂,ng₂,uf₂,rg₂,fy⟩ := bge_lift_point w hu hv vr sf sg first hn nn ny
  obtain ⟨f₃,g₃,_,_,nf₃,ng₃,uf₃,rg₃,fz⟩ := bge_lift_point w hu hv vr
    (bk_stride w sf hp.1 hp.2.1) (bk_stride w sg hp.1 hp.2.1) second hn nn nz
  obtain ⟨r₁,s₁,_,_,nr,ns,ur,rs,fd⟩ := bge_lift_point w hu hv vr dr ds b hn nn nd
  have left := fr n f₁ f₂ f₃ r₁ hn nn nf nf₂ nf₃ nr
  have right := gs n g₁ g₂ g₃ s₁ hn nn ng ng₂ ng₃ ns
  exact be_scan_add w (bge_lift_value w left uf uf₂ uf₃ ur)
    (bge_lift_value w right rg rg₂ rg₃ rs) fx fy fz fd

#print axioms bge_lift_value
#print axioms bge_lift_point
#print axioms bge_filter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
