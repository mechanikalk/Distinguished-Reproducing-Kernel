import BFrStop
import BFrUpgrade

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
variable {E₀ : X → Prop}

/-- The same endpoint works once the coprime prefix reaches r/k
    and the original prefix obeys the transferred slope d r. -/
theorem bfr_hit (w : rw_marked Q e o f M D P)
    (dst : BOData Q e o G) (hd : rc_count Q e o d)
    (dd : am_mul Q e o d d q) (hc : rc_count Q e o c) (cq : am_mul Q e o c q l)
    (ht : rc_count Q e o t) (hk : rc_count Q e o k)
    (tk : am_mul Q e o t k j) (jc : Within Q e o j c)
    (hr : rc_count Q e o r) (er : Within Q e o e r)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (bm : Within Q e o b m)
    (first : BOScan Q e o (BSmSize Q e o R) o m x)
    (rm : am_mul Q e o r m y) (kx : am_mul Q e o k x u) (yu : Within Q e o y u)
    (dr : am_mul Q e o d r s) (dm : am_mul Q e o d m n)
    (bound : ∀ v z g, am_mul Q e o t s g → BOScan Q e o (BSmSize Q e o G) o n z →
        am_mul Q e o g n v → Within Q e o z v) : BFrStop Q e o R G b d k l := by
  have hx := (biv_seen w first (fun _ _ _ _ _ hit => hit.1)).1
  have hn := count_mul w hd hm dm
  have hs := count_mul w hd hr dr
  have hq := count_mul w hd hd dd
  obtain ⟨z,second⟩ := bo_exists w (bmag_size_data w dst) (rc_null am_refl) hn
  obtain ⟨g,_,ts⟩ := cd_mul w ht hs
  obtain ⟨v,hv,sn⟩ := cd_mul w hs hn
  obtain ⟨f',_,tv⟩ := cd_mul w ht hv
  obtain ⟨a,ha,qx⟩ := cd_mul w hq hx
  obtain ⟨i,hi,qu⟩ := cd_mul w hq (count_mul w hk hx kx)
  obtain ⟨h,_,ti⟩ := cd_mul w ht hi
  obtain ⟨j',_,ca⟩ := cd_mul w hc ha
  have my := be_mono w hm er (am_one_right w (cd_axis w hm)) (aq_comm w rm (cd_axis w hm))
  have vf := bound f' z g ts second (am_compose w ts sn tv)
  have vi := be_mono w hq yu (aq_quad w dr dm dd rm sn) qu
  have ja := am_compose w tk (packet_commute w qx kx qu) ti
  have final := be_mono w ha jc (aq_comm w ja (cd_axis w ha)) (aq_comm w ca (cd_axis w ha))
  exact ⟨m,n,x,z,u,j',hm,nm,bm,dm,first,second,kx,within_trans w my yu,
    am_compose w cq qx ca,within_trans w vf (within_trans w (be_mono w ht vi tv ti) final)⟩

/-- An early high reading has no effect on the constant in the
    comparison. The upper endpoint remains arbitrary. -/
def BFrStage (Q : X → X → Prop) (e o : X) (R G : X → X → Prop) (b d k l r : X) : Prop :=
  ∃ a, rc_count Q e o a ∧ ∀ n, rc_count Q e o n →
    BFrStop Q e o R G b d k l ∨ BFrBand Q e o R a n r

#print axioms bfr_hit
#print axioms BFrStage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
