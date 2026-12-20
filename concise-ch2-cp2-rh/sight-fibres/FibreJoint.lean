import FibreGeometry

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

variable {h : X}

/-- For the joint reading put z = a², t = z + 3 and d = (k-h)/2.
    These are just the coordinates, without any curve equation. -/
def JointCoordinates (Q : X → X → Prop) (e o a k h y z t d : X) : Prop :=
  ∃ i j m, IntrinsicSum Q e e i ∧ IntrinsicSum Q i e j ∧ am_mul Q e o a a z ∧
    IntrinsicSum Q j z t ∧ am_mul Q e o j z m ∧ IntrinsicSum Q e m y ∧
    IntrinsicSum Q h d y ∧ IntrinsicSum Q y d k

/-- First-order test for d² = z(z+3)², with t = z+3.
    Its two coefficients vanish when 2d = 0 and t² + 2zt = 0. -/
def JointCritical (Q : X → X → Prop) (e o z t d : X) : Prop :=
  IntrinsicSum Q d d o ∧
    ∃ s q r, am_mul Q e o t t s ∧ am_mul Q e o z t q ∧
      IntrinsicSum Q q q r ∧ IntrinsicSum Q s r o

/-- Split the shifted cube into 1+3z and a(3+z).
    Group (1+z)+2a and a(1+z)+2z by parity in a. -/
theorem fibre_expand (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e i) (three : IntrinsicSum Q i e j)
    (aa : am_mul Q e o a a z) (jt : IntrinsicSum Q j z t)
    (jz : am_mul Q e o j z m) (ey : IntrinsicSum Q e m y)
    (atd : am_mul Q e o a t d) (ak : ac_shift Q e o a k) :
    IntrinsicSum Q y d k := by
  obtain ⟨u,l,eu,uu,ul⟩ := ak
  have g := an_group w
  have ra := ad_axis w aa
  obtain ⟨s,_,ez,_⟩ := ah_sum w am_unit (am_closed w aa ra)
  obtain ⟨p,_,ap,_⟩ := ah_sum w ra ra
  obtain ⟨q,aq,_⟩ := am_total w ra p
  obtain ⟨r,ar,_⟩ := am_total w ra s
  obtain ⟨v,au,_⟩ := am_total w ra u
  obtain ⟨b,al,_⟩ := am_total w ra l
  have az := ag_distrib w eu (am_one_right w ra) aa au
  have uv := ad_right w g eu am_one_left au uu
  have sq := raq_medial w eu (an_swap w az) ez ap uv
  have qz := ad_right w g three ((ri_double w two).mpr (ag_distrib w ap aa aa aq))
    am_one_left jz
  have sy := defect_assoc w ez (an_swap w qz) ey
  have si := defect_assoc w (an_swap w ez) (an_swap w three) (an_swap w jt)
  have pd := ag_distrib w (an_swap w si) (aq_comm w ((ri_double w two).mpr ap) ra) ar atd
  have rq := ag_distrib w sq ar aq al
  exact raq_medial w sq (an_swap w rq) sy pd (ad_right w g eu am_one_left al ul)

/-- Reconstruct the joint coordinates for the actual midpoint and half
    difference. The same half difference squares to the fibre parameter. -/
theorem fibre_joint (w : rw_marked Q e o f M D P) (neg : IntrinsicSum Q a n o)
    (coords : FibreCoordinates Q e o a n k h x y b) :
    ∃ z t d, JointCoordinates Q e o a k h y z t d ∧ am_mul Q e o n n z ∧
      am_mul Q e o a t d ∧ am_mul Q e o d d b ∧
      ∃ s, am_mul Q e o t t s ∧ am_mul Q e o z s b := by
  obtain ⟨u,v,d,eu,ev,⟨_,uu,uk⟩,⟨_,vv,vh⟩,_,hd,yd,dd⟩ := coords
  have g := an_group w
  have ra := az_diff_axis w am_unit (ad_axis w uu) eu
  have rn := az_diff_axis w am_unit (ad_axis w vv) ev
  obtain ⟨i,ri,two,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨j,rj,three,_⟩ := ah_sum w ri am_unit
  obtain ⟨z,aa,_⟩ := am_total w ra a
  obtain ⟨z',nn',_⟩ := am_total w rn n
  obtain ⟨_,an',_⟩ := am_total w ra n
  have nz := ag_distrib w (an_swap w neg) an' aa (am_zero_right w ra)
  have nz' := ag_distrib w neg (aq_comm w an' rn) nn' (am_zero_right w rn)
  have nn := am_move w nn' am_refl am_refl (an_unique w nz' nz)
  obtain ⟨t,rt,jt,_⟩ := ah_sum w rj (am_closed w aa ra)
  obtain ⟨m,jz,_⟩ := am_total w rj z
  obtain ⟨Y,ey⟩ := g.reversible.toProbeSum.total e m
  obtain ⟨D',atd,_⟩ := am_total w ra t
  obtain ⟨N,nt,_⟩ := am_total w rn t
  have yk := fibre_expand w two three aa jt jz ey atd ⟨u,_,eu,uu,uk⟩
  have yn := fibre_expand w two three nn jt jz ey nt ⟨v,_,ev,vv,vh⟩
  have hy := ro_back w yn (ad_right w g (an_swap w neg) nt atd am_zero_left)
  obtain ⟨p,dp⟩ := g.reversible.toProbeSum.total d d
  obtain ⟨q,dq⟩ := g.reversible.toProbeSum.total D' D'
  have pk := defect_assoc w dp (an_swap w hd) (an_swap w yd)
  have qk := defect_assoc w dq (an_swap w hy) (an_swap w yk)
  have eq := ri_half_unique w dq dp (g.cancel (an_swap w qk) (an_swap w pk) am_refl)
  have ye := g.single ((ag_rows w am_refl eq am_refl).mp hy) hd
  have ad := am_move w atd am_refl am_refl eq
  obtain ⟨s,tt,_⟩ := am_total w rt t
  obtain ⟨_,zs,_⟩ := am_total w (am_closed w aa ra) s
  have same := am_congr w (rr_square_product w aa tt ad zs) dd am_refl am_refl
  exact ⟨z,t,d,⟨i,j,m,two,three,aa,jt,jz,(ag_rows w am_refl am_refl ye).mp ey,hd,yd⟩,
    nn,ad,dd,s,tt,am_move w zs am_refl am_refl same⟩

/-- A joint singularity occurs exactly at an equal reading of two
    distinct opposites. The slope equation r²=z has precisely those
    solutions there. At t ≠ 0, t times the slope determines it uniquely. -/
def JointTest (Q : X → X → Prop) (e o a n k h z t d : X) : Prop :=
  (JointCritical Q e o z t d ↔ SameRow Q t o) ∧
  (JointCritical Q e o z t d ↔ SameRow Q k h ∧ ¬ SameRow Q a n) ∧
  (JointCritical Q e o z t d → SameRow Q d o ∧
    ∀ r, am_mul Q e o r r z ↔ SameRow Q r a ∨ SameRow Q r n) ∧
  (¬ SameRow Q t o → ∀ r, am_mul Q e o t r d → SameRow Q r a)

theorem fibre_joint_test (w : rw_marked Q e o f M D P) (neg : IntrinsicSum Q a n o)
    (coords : FibreCoordinates Q e o a n k h x y b)
    (joint : JointCoordinates Q e o a k h y z t d)
    (nn : am_mul Q e o n n z) (ad : am_mul Q e o a t d) (dd : am_mul Q e o d d b) :
    JointTest Q e o a n k h z t d := by
  obtain ⟨i,j,_,two,three,aa,jt,_,_,_,_⟩ := joint
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  have live := (ro_rise w (ro_add w (ro_unit w).1 (ro_unit w).1 two) (ro_unit w) three).2
  have rz := am_closed w aa (ad_axis w aa)
  have rt := an_sum_axis w (an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three) rz jt
  have van : SameRow Q t o → SameRow Q d o := fun zt => (am_zero w ad).mpr (.inr zt)
  have first : JointCritical Q e o z t d ↔ SameRow Q t o := by
    constructor
    · rintro ⟨ds,s,q,r,tt,zt,qr,sr⟩
      have dz := ri_half_unique w ds (zero o).1 am_refl
      rcases (am_zero w ad).mp dz with ao|to'
      · have qo := (am_zero w zt).mpr (.inl ((am_zero w aa).mpr (.inl ao)))
        have ro := am_trans (am_rev ((rc_add_zero w qo).mp qr)) qo
        exact ((am_zero w tt).mp ((rc_add_zero w ro).mp sr)).elim (fun v => v) (fun v => v)
      exact to'
    intro to'
    have oo := (zero o).1
    exact ⟨(rc_add_zero w (van to')).mpr (van to'),o,o,o,
      am_move w (am_zero_right w rt) am_refl (am_rev to') am_refl,
      am_move w (am_zero_right w rz) am_refl (am_rev to') am_refl,oo,oo⟩
  have hit := (fibre_measured w neg coords).2.2
  refine ⟨first,⟨?_,?_⟩,?_,fun nz _ tr => (am_cancel w nz tr (aq_comm w ad rt)).mpr am_refl⟩
  · intro crit
    have to' := first.mp crit
    have bo := (am_zero w dd).mpr (.inl (van to'))
    refine ⟨hit.mp ((fibre_singular w).mpr bo),?_⟩
    intro eq
    have ao := ri_half_unique w ((ag_rows w am_refl (am_rev eq) am_refl).mp neg) (zero o).1 am_refl
    have zo := (am_zero w aa).mpr (.inl ao)
    exact live (am_trans ((rc_add_zero w zo).mp jt) to')
  · rintro ⟨eq,ne⟩
    have bo := (fibre_singular w).mp (hit.mpr eq)
    have dz := ((am_zero w dd).mp bo).elim (fun u => u) (fun u => u)
    apply first.mpr
    apply ((am_zero w ad).mp dz).resolve_left
    intro ao
    exact ne (am_trans ao (am_rev ((rc_add_zero w ao).mp (an_swap w neg))))
  intro crit
  refine ⟨van (first.mp crit),?_⟩
  intro r
  constructor
  · intro rr
    rcases rr_square_split w aa rr with ar|ar
    · exact .inl (am_rev ar)
    exact .inr (an_unique w ar neg)
  rintro (ar|nr)
  · exact am_move w aa (am_rev ar) (am_rev ar) am_refl
  exact am_move w nn (am_rev nr) (am_rev nr) am_refl

/-- Both equations use the very same d² and the same measured midpoint. -/
def JointResult (Q : X → X → Prop) (e o a n k h y b : X) : Prop :=
  ∃ z t d, JointCoordinates Q e o a k h y z t d ∧ am_mul Q e o n n z ∧
    am_mul Q e o a t d ∧ am_mul Q e o d d b ∧
    (∃ s, am_mul Q e o t t s ∧ am_mul Q e o z s b) ∧ JointTest Q e o a n k h z t d

theorem fibre_joint_result (w : rw_marked Q e o f M D P) (neg : IntrinsicSum Q a n o)
    (coords : FibreCoordinates Q e o a n k h x y b) :
    JointResult Q e o a n k h y b := by
  obtain ⟨z,t,d,read,nn,ad,dd,eq⟩ := fibre_joint w neg coords
  exact ⟨z,t,d,read,nn,ad,dd,eq,fibre_joint_test w neg coords read nn ad dd⟩

#print axioms JointCoordinates
#print axioms JointCritical
#print axioms fibre_expand
#print axioms fibre_joint
#print axioms JointTest
#print axioms fibre_joint_test
#print axioms JointResult
#print axioms fibre_joint_result
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
