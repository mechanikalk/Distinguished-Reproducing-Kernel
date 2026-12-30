import BCrSupport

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

/-- The factor only needs to share its primes with t. No upper
    bound on its exponents is used in the product calculation. -/
theorem bcr_value (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (dt : ∀ p, CountPrime Q e o p → CountDvd Q e o p d → CountDvd Q e o p t)
    (da : G d a) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (start : BKStride Q e o (BSpRough Q e o t G) d n x)
    (last : BSlSlice Q e o d t G n y) : am_mul Q e o a x y := by
  have ra := am_star_axis w (whole_real w (data.2.1 d a hd nd da))
  refine bsl_column (F:=BSpRough Q e o t G) w
    (bsp_rough_data w (bb_pass_data w data hd nd) ht nt) ra ?_ hd nd hn nn start last
  rintro m u v hm nm (⟨no,uo⟩|⟨yes,mu⟩) (⟨bad,vo⟩|⟨clean,i,dm,iv⟩)
  · exact am_move w (am_zero_right w ra) am_refl (am_rev uo) (am_rev vo)
  · exact (no clean).elim
  · exact (bad yes).elim
  exact bsl_product w data one fac hd nd hm nm
    (fun p hp pm pd => yes p hp pm (dt p hp pd)) dm da mu iv

theorem bcr_window (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (dt : ∀ p, CountPrime Q e o p → CountDvd Q e o p d → CountDvd Q e o p t)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hm : rc_count Q e o m) (km : am_mul Q e o k m j)
    (da : G d a) (kd : am_mul Q e o k d r) (box : Box Q e o a r)
    (hN : rc_count Q e o N) (nN : ¬ SameRow Q N o)
    (test : ∀ i u, rc_count Q e o i → BENear Q e o d N i →
      BOTotal Q e o (BSpRough Q e o t G) i u → BEBox Q e o j e i u)
    (hit : BOTotal Q e o (BSlSlice Q e o d t G) N v) : BEBox Q e o m e N v := by
  have rough := bsp_rough_data w data ht nt
  have dst := bsl_data w data hd nd ht nt
  have ra := am_star_axis w (whole_real w (data.2.1 d a hd nd da))
  obtain ⟨z,obs⟩ := (bk_at_data w rough hN).1 d hd nd
  have av := bsl_total (F:=BKStride Q e o (BSpRough Q e o t G) d) w dst ra
    (fun _ _ _ => bcr_value w data one fac hd nd ht nt dt da) obs hit
  have hr := count_mul w hk hd kd
  obtain ⟨l,_,rm⟩ := cd_mul w hr hm
  have dj := bhc_assoc w (aq_comm w kd (cd_axis w hd)) km rm
  have high := be_stride w rough hd nd (count_mul w hk hm km) (count_one w) dj hN nN test obs
  exact be_reduce w hr (aq_live w kd nk nd) hm (count_one w) hN
    (bo_signed w (bo_sum_data w dst) hit) rm (am_one_right w (cd_axis w hr))
    (be_times w box av (am_one_right w (cd_axis w hr)) high)

/-- Two steps cover both indices used by interpolation. -/
theorem bcr_lower (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ha : rc_count Q e o a) (two : IntrinsicSum Q e e p) (ap : IntrinsicSum Q a p n)
    (dn : am_mul Q e o d n x) (xn : Within Q e o x N)
    (hi : rc_count Q e o i) (near : BENear Q e o d N i) : Within Q e o a i := by
  obtain ⟨u,v,r,di,_,ud,vd,nw⟩ := near
  obtain ⟨s,_,da⟩ := cd_mul w hd ha
  obtain ⟨t,_,dp⟩ := cd_mul w hd (rc_succ (count_one w) two)
  have dd := ag_distrib w two (am_one_right w (cd_axis w hd)) (am_one_right w (cd_axis w hd)) dp
  have left := ag_distrib w ap da dp dn
  have right := az_rotate w ud dd vd
  exact be_order w hd nd ha hi da di (be_skip w left right (within_trans w xn nw))

#print axioms bcr_value
#print axioms bcr_window
#print axioms bcr_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
