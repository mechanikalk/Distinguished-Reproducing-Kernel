import HNObserve
import HNWave
import HNLift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a h k r x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V B₀ C₀ : (X × (α → X)) × (X × (α → X))}

/-- Read the same input in the opposite order. The square of the
    signed value is fixed by the adjoint, so the multiplier survives.
    The original observer can be any presentation of the input rows. -/
theorem hn_measured_signal (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (mem : R φ ρ) (ev : HTEigen Q e o F R h ((e,φ),(k,ρ)) ((h,φ),(e,ρ)))
    (hh : am_mul Q e o h h a) (same : HKSame Q e o I U V)
    (vb : HOAction Q e o F R V B₀) (bc : HOAction Q e o F R B₀ C₀)
    (left : HTRead Q e o F U.1 (e,φ) x) (right : HTRead Q e o F C₀.1 (e,φ) y)
    (cr : HTRead Q e o F (e,φ) C₀.1 r) :
    am_mul Q e o a x y := by
  obtain ⟨p,vp⟩ := ht_read_total (A:=V.1) (B:=(e,φ)) w idx (ho_valid vb.1).1 am_unit
  obtain ⟨q,vq⟩ := ht_read_total (A:=(e,φ)) (B:=V.1) w idx am_unit (ho_valid vb.1).1
  have real := ht_real w idx ev
  have square := ac_star_product w real real hh hh
  have signal := hn_first_signal w idx mem ev hh vb bc vq cr
  have qx := am_star_move w (ht_read_star w idx vq vp) am_refl
    (am_rev (hk_read_change w idx same.1 left vp))
  obtain ⟨t,ax,_⟩ := am_total w (ad_axis w signal) x
  have rt := ac_star_product w square qx signal ax
  exact am_move w ax am_refl am_refl (am_star_congr w rt (ht_read_star w idx cr right) am_refl)

/-- The two observers in a comparison acquire the same multiplier.
    Their difference therefore satisfies the wave equation even when
    the advanced comparison uses different representatives. -/
theorem hn_measured_wave (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V)
    (seed : HOSpace Q e o F R N) (mem : R φ ρ)
    (ev : HTEigen Q e o F R h ((e,φ),(k,ρ)) ((h,φ),(e,ρ)))
    (hh : am_mul Q e o h h a) (az : IntrinsicSum Q a z o) :
    HNWave Q e o (HNView Q e o I F R N) (HNTwice Q e o F R) z (HNRead Q e o F φ) := by
  have grp := an_group w
  constructor
  · intro Δ view
    obtain ⟨U,V,uv⟩ := view.1
    have blind := view.2.1 U V uv
    obtain ⟨x,ux⟩ := ht_read_total (A:=U.1) (B:=(e,φ)) w idx (ho_valid blind.1).1 am_unit
    obtain ⟨y,vy⟩ := ht_read_total (A:=V.1) (B:=(e,φ)) w idx (ho_valid blind.2.1).1 am_unit
    obtain ⟨c,yc⟩ := grp.reversible.onto y x
    exact ⟨c,U,V,x,y,uv,ux,vy,yc⟩
  rintro Δ view c d ⟨U,V,x,y,uv,ux,vy,yc⟩ ⟨Y,Z,r,s,yz,yr,zs,sd⟩
  have next := hn_forward w idx total seed (hn_forward w idx total seed view)
  have blind := next.2.1 Y Z yz
  obtain ⟨i,yi⟩ := ht_read_total (A:=(e,φ)) (B:=Y.1) w idx am_unit (ho_valid blind.1).1
  obtain ⟨j,zj⟩ := ht_read_total (A:=(e,φ)) (B:=Z.1) w idx am_unit (ho_valid blind.2.1).1
  obtain ⟨B,C,bc,by',cz⟩ := yz
  obtain ⟨A,G,ag,ab,gc⟩ := bc
  obtain ⟨ua,vg⟩ := view.2.2 U V A G uv ag
  have xr := hn_measured_signal w idx mem ev hh ua ab by' ux yr yi
  have ys := hn_measured_signal w idx mem ev hh vg gc cz vy zs zj
  have ra := ad_axis w xr
  obtain ⟨b,ac,_⟩ := am_total w ra c
  have bd := grp.cancel (ag_distrib w yc ys ac xr) sd am_refl
  obtain ⟨t,zc,_⟩ := am_total w (az_diff_axis w ra (am_null w) az) c
  exact ⟨t,zc,ad_right w grp (an_swap w az) zc (am_move w ac am_refl am_refl bd) am_zero_left⟩

/-- A singleton comparison detects any failure of first-slot
    agreement between two observers that agree on the orbit. -/
theorem hn_first_zero (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (blank : HNZero Q o (HNView Q e o I F R N) (HNRead Q e o F φ)) :
    HNFirst Q e o F R N φ := by
  intro U V blind x y ux vy
  obtain ⟨a,ua⟩ := ht_read_total (A:=U.1) (B:=(e,φ)) w idx (ho_valid blind.1).1 am_unit
  obtain ⟨b,vb⟩ := ht_read_total (A:=V.1) (B:=(e,φ)) w idx (ho_valid blind.2.1).1 am_unit
  obtain ⟨c,bc⟩ := (an_group w).reversible.onto b a
  have co := blank _ (hn_singleton w blind) c ⟨U,V,a,b,⟨rfl,rfl⟩,ua,vb,bc⟩
  exact am_star_congr w (ht_read_star w idx ua ux) (ht_read_star w idx vb vy)
    (am_rev ((rc_add_zero w co).mp bc))

#print axioms hn_measured_signal
#print axioms hn_measured_wave
#print axioms hn_first_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
