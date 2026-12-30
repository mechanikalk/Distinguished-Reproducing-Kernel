import BWsHarmonic1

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

/-- Retain both bounds on the same prefix through (k+1)x. Charge
    the first block through x to itself, and the j-th further block
    to the term at j, which also fits under the first block. -/
theorem bws_harmonic_stack (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hl : rc_count Q e o l)
    (rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      F i y → rc_count Q e o y ∧ am_mul Q e o i y l)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (left : BOScan Q e o F o x u) (hu : rc_count Q e o u) (lu : Within Q e o l u)
    (hk : rc_count Q e o k) (kj : IntrinsicSum Q k e j)
    (jx : am_mul Q e o j x m) (lim : Within Q e o m n)
    (short : BOScan Q e o F o k r) (full : BOScan Q e o F o m v) :
    ∃ a b, IntrinsicSum Q u r a ∧ am_mul Q e o j u b ∧
      Within Q e o v a ∧ Within Q e o v b := by
  refine rc_induct hk (fun k => ∀ j m r v,
    IntrinsicSum Q k e j → am_mul Q e o j x m → Within Q e o m n →
    BOScan Q e o F o k r → BOScan Q e o F o m v →
    ∃ a b, IntrinsicSum Q u r a ∧ am_mul Q e o j u b ∧
      Within Q e o v a ∧ Within Q e o v b) ?_ ?_ j m r v kj jx lim short full
  · intro k ko j m r v kj jx _ short full
    have ej := (rc_add_zero w ko).mp (an_swap w kj)
    have xm := am_congr w (show am_mul Q e o e x x from am_one_left) jx ej am_refl
    have uv := bo_prefix w am_refl (fun a b p q ha na _ => data.2.2 a b p q ha na)
      left full xm
    have vu : Within Q e o v u := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev uv)⟩
    exact ⟨u,u,(rc_add_zero w (bk_empty w ko short)).mpr am_refl,
      am_move w am_one_left ej am_refl am_refl,vu,vu⟩
  intro i k hi ih ik j m r v kj jx lim short full
  have hk := rc_succ hi ik
  have nk := roc_live w hi ik
  obtain ⟨b,hb,kx⟩ := cd_mul w hk hx
  have bx := ad_right w (an_group w) kj kx am_one_left jx
  obtain ⟨p,old⟩ := bo_exists w data (rc_null am_refl) hb
  obtain ⟨q,prior⟩ := bo_exists w data (rc_null am_refl) hi
  obtain ⟨a,c,uq,ku,pa,pc⟩ := ih k b q p ik kx (within_trans w ⟨x,hx,bx⟩ lim) prior old
  obtain ⟨y,ky⟩ := data.1 k hk nk
  obtain ⟨t,pt,ty,yl⟩ := bws_harmonic_next w data hl rule hx nx hk nk kx bx lim old full ky
  obtain ⟨d,ay⟩ := (an_group w).reversible.toProbeSum.total a y
  obtain ⟨g,_,ju⟩ := cd_mul w (rc_succ hk kj) hu
  exact ⟨d,g,az_rotate w uq (bk_next w data hi ik prior ky short) ay,ju,
    bds_harmonic_add w pa ty pt ay,
    bds_harmonic_add w pc (within_trans w ty (within_trans w yl lu)) pt
      (ad_right w (an_group w) kj ku am_one_left ju)⟩

#print axioms bws_harmonic_stack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
