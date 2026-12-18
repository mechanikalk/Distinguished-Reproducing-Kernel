import RHGramCubic
import RHPhaseExample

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
variable {g h : X} {sign : Bool} {A B C : X × X}

/-- At any uncentered argument l recover h = l − 1 by the internal sum.
    Evaluating the matrix lI − H is evaluating hI − (H − I). -/
theorem gram_packet_cubic (w : rw_marked Q e o f M D P)
    (tri : GramTriangle Q e o sign A B C a b c r d)
    (rs : am_star Q e o r s) (rl : Aligned Q e l) :
    ∃ h, IntrinsicSum Q e h l ∧ (∃ k, GramCharacteristic Q e o sign A B C h k) ∧
      ∀ k, GramCharacteristic Q e o sign A B C h k ↔ RankCubic Q e o a b c r s h k := by
  obtain ⟨h,eh⟩ := (an_group w).reversible.onto e l
  have rh := az_diff_axis w am_unit rl eh
  exact ⟨h,eh,gram_characteristic_total w tri rh,fun _ => gram_characteristic w tri rs rh⟩

/-- At uncentered argument zero the three columns of the determinant
    change sign. Its value is the negative of the normalized volume. -/
theorem gram_characteristic_constant (w : rw_marked Q e o f M D P)
    (norm : GramNormalized Q e o sign A B C d) (en : IntrinsicSum Q e n o) :
    ∃ k, GramCharacteristic Q e o sign A B C n k ∧ IntrinsicSum Q d k o := by
  obtain ⟨x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,det⟩ := norm
  have group := an_group w
  obtain ⟨x',xx,_⟩ := group.inverse x
  obtain ⟨u',uu,_⟩ := group.inverse u
  obtain ⟨y',yy,_⟩ := group.inverse y
  obtain ⟨z',zz,_⟩ := group.inverse z
  obtain ⟨v',vv,_⟩ := group.inverse v
  obtain ⟨t',tt,_⟩ := group.inverse t
  have nn := (an_left w en).mpr (an_swap w en)
  have ne := am_one_right w (ad_axis w nn)
  have one : hp_smul Q e o n (e,x,u) (n,x',u') :=
    ⟨ne,(an_left w en).mpr xx,(an_left w en).mpr uu⟩
  have two : hp_smul Q e o n (y,e,z) (y',n,z') :=
    ⟨(an_left w en).mpr yy,ne,(an_left w en).mpr zz⟩
  have three : hp_smul Q e o n (v,t,e) (v',t',n) :=
    ⟨(an_left w en).mpr vv,(an_left w en).mpr tt,ne⟩
  obtain ⟨k,vol,nk⟩ := gram_det_scale w det one two three nn am_one_left
  exact ⟨k,⟨x,u,y,z,v,t,ab,ac,ba,bc,ca,cb,x',u',y',z',v',t',xx,uu,yy,zz,vv,tt,vol⟩,
    (an_left w en).mp nk⟩

/-- The two compact triples have the same three pair readings. Their
    characteristic values differ at every common argument. -/
theorem phase_cubic (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    ∃ x y z a b c r s d t,
      GramTriangle Q e o true (e,o) (e,x) (e,y) a b c r d ∧
      GramTriangle Q e o true (e,o) (e,x) (e,z) a b c s t ∧ ¬ SameRow Q d t ∧
      ∀ h, Aligned Q e h → ∃ i j, GramCharacteristic Q e o true (e,o) (e,x) (e,y) h i ∧
        GramCharacteristic Q e o true (e,o) (e,x) (e,z) h j ∧ ¬ SameRow Q i j := by
  obtain ⟨x,y,z,a,b,c,r,s,d,t,i,j,left,right,rr,ss,_,ri,sj,gap,dt⟩ := phase_example w pin
  refine ⟨x,y,z,a,b,c,r,s,d,t,left,right,dt,?_⟩
  intro h rh
  obtain ⟨p,hp⟩ := gram_characteristic_total w left rh
  obtain ⟨q,hq⟩ := gram_characteristic_total w right rh
  have cmp := rank_cubic_compare w ((gram_characteristic w left rr rh).mp hp)
    ((gram_characteristic w right ss rh).mp hq) ri sj
  exact ⟨p,q,hp,hq,fun eq => gap (cmp.mp eq)⟩

/-- The value is unique as a row even when there are several names
    for the entries of the normalized matrix. -/
theorem gram_characteristic_single (w : rw_marked Q e o f M D P)
    (tri : GramTriangle Q e o sign A B C a b c r d)
    (one : GramCharacteristic Q e o sign A B C h i)
    (two : GramCharacteristic Q e o sign A B C h j) : SameRow Q i j := by
  obtain ⟨_,_,_,_,_,rs,_,_,rk,_,_⟩ := gram_triangle_identity w tri
  exact (rank_cubic_compare w (gram_characteristic_value w tri rs one)
    (gram_characteristic_value w tri rs two) rk rk).mpr am_refl

/-- At every common argument, every output of one determinant differs
    from every output of the other. In particular they share no root. -/
theorem phase_disjoint (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    ∃ x y z a b c r s d t,
      GramTriangle Q e o true (e,o) (e,x) (e,y) a b c r d ∧
      GramTriangle Q e o true (e,o) (e,x) (e,z) a b c s t ∧ ¬ SameRow Q d t ∧
      ∀ h i j, GramCharacteristic Q e o true (e,o) (e,x) (e,y) h i →
        GramCharacteristic Q e o true (e,o) (e,x) (e,z) h j → ¬ SameRow Q i j := by
  obtain ⟨x,y,z,a,b,c,r,s,d,t,left,right,dt,gap⟩ := phase_cubic w pin
  refine ⟨x,y,z,a,b,c,r,s,d,t,left,right,dt,?_⟩
  intro h i j one two eq
  have rh : Aligned Q e h := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,matrix⟩ := one
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,det⟩ := matrix
    exact det.1.1
  obtain ⟨_,_,hp,hq,ne⟩ := gap h rh
  exact ne (am_trans (gram_characteristic_single w left hp one)
    (am_trans eq (gram_characteristic_single w right two hq)))

#print axioms gram_packet_cubic
#print axioms gram_characteristic_constant
#print axioms phase_cubic
#print axioms gram_characteristic_single
#print axioms phase_disjoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
