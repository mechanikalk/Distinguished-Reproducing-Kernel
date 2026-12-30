import BYwProgression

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A nonzero scan of hits forces the modulus to fit under sn. -/
theorem byw_mark_limit (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (ha : rc_count Q e o a)
    (sn : am_mul Q e o s n t)
    (scan : BOScan Q e o (BFsKeep Q o (BYwMark Q e o s a) (BAOnes Q e)) o n h) :
    rc_count Q e o h ∧ (SameRow Q h o ∨ Within Q e o a t) := by
  refine scan (fun i v => Within Q e o i n →
    rc_count Q e o v ∧ (SameRow Q v o ∨ Within Q e o a t)) ?_ ?_ (bo_inside w)
  · exact fun _ _ _ vo _ => ⟨rc_null vo,.inl vo⟩
  intro j i u v hj ih ji step lim
  obtain ⟨hu,old⟩ := ih (within_trans w ⟨e,count_one w,ji⟩ lim)
  have hi := rc_succ hj ji
  obtain ⟨_,x,read,ux⟩ := step.resolve_right (fun miss => miss.1 (cd_zero w hi am_refl))
  rcases read with ⟨⟨k,z,m,hk,ki,sk,zm,dvd⟩,xe⟩|⟨_,xo⟩
  · refine ⟨rc_succ hu ((ag_rows w am_refl xe am_refl).mp ux),.inr ?_⟩
    obtain ⟨_,_,si⟩ := cd_mul w hs hi
    have ms := bds_harmonic_add w (bo_inside w) (be_pos w hs ns) zm
      (ag_distrib w ki sk (am_one_right w (cd_axis w hs)) si)
    have am := divisor_within w ha (roc_live w (count_mul w hs hk sk) zm) dvd
    exact within_trans w am (within_trans w ms (be_mono w hs lim si sn))
  have uv := (rc_add_zero w xo).mp ux
  exact ⟨count_move w hu uv,old.elim (fun uo => .inl (am_trans (am_rev uv) uo)) Or.inr⟩

/-- Shrink the rate charged between successive hits to u ≤ a.
    The first hit need only be paid for when a fits under sn. -/
theorem byw_charge_one (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (hn : rc_count Q e o n)
    (ha : rc_count Q e o a) (hu : rc_count Q e o u) (hm : rc_count Q e o m)
    (sn : am_mul Q e o s n t)
    (scan : BOScan Q e o (BFsKeep Q o (BYwMark Q e o s a) (BAOnes Q e)) o n h)
    (ua : Within Q e o u a) (rate : Within Q e o a t → Within Q e o u m)
    (uh : am_mul Q e o u h x) (nm : IntrinsicSum Q n m y) : Within Q e o x y := by
  obtain ⟨hh,ok⟩ := byw_mark_limit w hs ns ha sn scan
  rcases rc_cases hh with ho|⟨i,hi,ih⟩
  · have xo := (am_zero w uh).mpr (.inr ho)
    exact ⟨y,count_add w hn hm nm,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  obtain ⟨b,_,ah⟩ := cd_mul w ha hh
  obtain ⟨c,na⟩ := (an_group w).reversible.toProbeSum.total n a
  obtain ⟨v,_,ai⟩ := cd_mul w ha hi
  obtain ⟨z,_,ui⟩ := cd_mul w hu hi
  have vn := bmo_loss_cancel w (ag_distrib w ih ai (am_one_right w (cd_axis w ha)) ah) na
    (byw_progression w ha scan ah na)
  have zv := be_mono w hi ua (aq_comm w ui (cd_axis w hi)) (aq_comm w ai (cd_axis w hi))
  exact bds_harmonic_add w (within_trans w zv vn) (rate (ok.resolve_left (roc_live w hi ih)))
    (ag_distrib w ih ui (am_one_right w (cd_axis w hu)) uh) nm

/-- If a square modulus has a hit then j² ≤ p ≤ r = d². -/
theorem byw_charge_root (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hd : rc_count Q e o d) (hp : rc_count Q e o p)
    (rr : am_mul Q e o r r t) (dd : am_mul Q e o d d r) (pp : am_mul Q e o p p q)
    (hj : rc_count Q e o j) (jj : am_mul Q e o j j m)
    (mj : am_mul Q e o m j u) (md : am_mul Q e o m d v)
    (mp : Within Q e o m p) (qt : Within Q e o q t) : Within Q e o u v := by
  obtain ⟨_,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have pr := bmo_order w hp hr (count_one w) two
    (rpow_succ (rpow_one w (cd_axis w hp)) two pp)
    (rpow_succ (rpow_one w (cd_axis w hr)) two rr) qt
  have jd := bmo_order w hj hd (count_one w) two
    (rpow_succ (rpow_one w (cd_axis w hj)) two jj)
    (rpow_succ (rpow_one w (cd_axis w hd)) two dd) (within_trans w mp pr)
  exact be_mono w (count_mul w hj hj jj) jd mj md

#print axioms byw_mark_limit
#print axioms byw_charge_one
#print axioms byw_charge_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
