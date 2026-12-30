import BRvPower
import BRvLimit
import BRvPair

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

/-- Once r is beyond the original power estimate, the total of the
    remainder at each i is either zero or the original total itself.
    Both signs therefore have the same power bound, now at all i. -/
theorem brv_low (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (tail : BRvTail Q e o G r R) (hr : rc_count Q e o r)
    (hm : rc_count Q e o m) (dr : Within Q e o d r) (hc : rc_count Q e o c)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k)
    (bound : ∀ i v x p z, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o d i →
      BOTotal Q e o G i v → am_mul Q e o m v x → rpow_at Q e o i b p →
      am_mul Q e o c p z →
      ∃ a u, rc_count Q e o a ∧ Box Q e o x a ∧ rpow_at Q e o a k u ∧ Within Q e o u z)
    (sign : SameRow Q j m ∨ IntrinsicSum Q m j o) :
    ¬ BMoHigh Q e o R o n j c k b := by
  rintro ⟨i,_,v,y,u,p,z,hi,ni,_,_,read,jv,hy,yu,ip,cp,high⟩
  obtain ⟨x,ix⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hi
  rcases bds_bound w (.inl hi) hr with ri|ir
  · obtain ⟨s,mx,_⟩ := am_total w (cd_axis w hm) x
    have vx := (tail i x v hi ix read).2 ri
    have jx := am_move w jv am_refl vx am_refl
    obtain ⟨a,t,ha,sa,at',tz⟩ := bound i x s p z hi ni
      (within_trans w dr (by obtain ⟨q,hq,_,rq⟩ := ri; exact ⟨q,hq,rq⟩)) ix mx ip cp
    have ya : Box Q e o y a := by
      rcases sign with jm|mj
      · exact bo_box w (am_congr w mx jx (am_rev jm) am_refl) sa
      exact be_neg w (ad_right w (an_group w) mj mx jx am_zero_left) sa
    exact read_no_back w high (within_trans w (bmo_mono w hy ha (bk_upper w ya) yu at') tz)
  have yo := (am_zero w jv).mpr (.inr ((tail i x v hi ix read).1 ir))
  obtain ⟨_,yp,_⟩ := bmo_pow w hy hl
  have uo := (am_zero w ((rpow_step w yp lk).mp yu)).mpr (.inl yo)
  have hz := count_mul w hc (bmo_count w hi ip) cp
  exact read_no_back w high ⟨z,hz,an_swap w ((rc_add_zero w uo).mpr am_refl)⟩

/-- One cutoff controls the remainder for every larger cut, every
    presentation of that remainder, and every endpoint. -/
def BRvUniform (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b, rc_count Q e o b ∧ ∀ r R, rc_count Q e o r → Within Q e o b r →
      BOData Q e o R → BRvTail Q e o G r R →
      ∀ n v x s, rc_count Q e o n → BOTotal Q e o (BODiv Q e o R) n v →
        am_mul Q e o m v x → am_mul Q e o n n s → Box Q e o x s

theorem brv_uniform (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (power : BRvPower Q e o G) : BRvUniform Q e o G := by
  obtain ⟨l,k,b,hl,lk,sum,all⟩ := power
  intro m hm nm
  obtain ⟨c,d,hc,hd,bound⟩ := all m hm nm
  have hk := rc_succ hl lk
  obtain ⟨g,kg,hg⟩ := bmo_pow w hk hk
  obtain ⟨a,ha,gc⟩ := cd_mul w hg hc
  obtain ⟨B,hB,after⟩ := bb_middle_after w ha hd
  refine ⟨B,hB,?_⟩
  intro r R hr Br rest tail n v x s hn total mv sq
  obtain ⟨ar,dr,_⟩ := after r Br
  have blank : ∀ i y, rc_count Q e o i → Within Q e o i r →
      BOTotal Q e o R i y → SameRow Q y o := by
    intro i y hi ir iy
    obtain ⟨u,iu⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hi
    exact (tail i u y hi iu iy).1 ir
  have side : ∀ j y, Whole Q e o j → (SameRow Q j m ∨ IntrinsicSum Q m j o) →
      am_mul Q e o j v y → Within Q e o y s :=
    fun _ _ hj sign jv => brv_limit w rest hj hc hl lk sum kg gc hr ar blank hn
      (brv_low w data tail hr hm dr hc hl lk bound sign) total jv sq
  obtain ⟨j,mj⟩ := (an_group w).reversible.onto m o
  have hj : Whole Q e o j := .inr ⟨m,hm,mj⟩
  obtain ⟨y,jv,_⟩ := am_total w (am_star_axis w (whole_real w hj)) v
  have hv := bo_signed w (bo_sum_data w (bo_repeat_data w rest)) total
  exact bds_box w (whole_mul w (.inl hm) hv mv)
    (ad_right w (an_group w) mj mv jv am_zero_left)
    (side m x (.inl hm) (.inl am_refl) mv) (side j y hj (.inr mj) jv)

#print axioms brv_low
#print axioms BRvUniform
#print axioms brv_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
