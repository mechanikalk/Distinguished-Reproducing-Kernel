import BInEdge
import BInSum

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Select the two cofactor rows that miss p, and the row whose
    indices carry exactly one p. All three are actual double totals. -/
def BInFace (Q : X → X → Prop) (e o p : X) (G H : X → X → Prop)
    (m N x y z : X) : Prop :=
  (∃ r t, rc_count Q e o r ∧ IntrinsicSum Q r e p ∧
    am_mul Q e o p m t ∧ IntrinsicSum Q t r N) ∧
  BOTotal Q e o (BSpRough Q e o p G) m x ∧
  BOTotal Q e o (BSpRough Q e o p H) m y ∧
  BOTotal Q e o (BSlSlice Q e o p p G) N z

theorem bin_face_exists (w : rw_marked Q e o f M D P)
    (src : BOData Q e o G) (aux : BOData Q e o H)
    (hp : CountPrime Q e o p) (hm : rc_count Q e o m) :
    ∃ N x y z, BInFace Q e o p G H m N x y z := by
  obtain ⟨r,hr,rp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨t,ht,pt⟩ := cd_mul w hp.1 hm
  obtain ⟨N,tr⟩ := (an_group w).reversible.toProbeSum.total t r
  have zero : rc_count Q e o o := rc_null am_refl
  obtain ⟨x,mx⟩ := bo_exists w (bo_sum_data w (bsp_rough_data w src hp.1 hp.2.1)) zero hm
  obtain ⟨y,my⟩ := bo_exists w (bo_sum_data w (bsp_rough_data w aux hp.1 hp.2.1)) zero hm
  obtain ⟨z,Nz⟩ := bo_exists w (bo_sum_data w (bsl_data w src hp.1 hp.2.1 hp.1 hp.2.1))
    zero (count_add w ht hr tr)
  exact ⟨N,x,y,z,⟨r,t,hr,rp,pt,tr⟩,mx,my,Nz⟩

/-- The multiplicity i survives both sums and the return to the
    original endpoint scale. No nonvanishing of a or sign test is used. -/
theorem bin_face (w : rw_marked Q e o f M D P)
    (src : BOData Q e o G) (aux : BOData Q e o H) (hp : CountPrime Q e o p)
    (ra : Aligned Q e a) (hi : rc_count Q e o i) (edge : BInEdge Q e o p a i G H)
    (hm : rc_count Q e o m) (face : BInFace Q e o p G H m N x y z) :
    ∃ v, BInLinear Q e o a i x y v ∧ am_mul Q e o p v z := by
  obtain ⟨⟨r,t,hr,rp,pt,tr⟩,left,right,last⟩ := face
  have co := bsp_rough_data w aux hp.1 hp.2.1
  have col := bsp_rough_data w (bb_pass_data w src hp.1 hp.2.1) hp.1 hp.2.1
  obtain ⟨v,read⟩ := bo_exists w (bo_sum_data w col) (rc_null am_refl) hm
  refine ⟨v,bin_linear_total (F:=BSpRough Q e o p G) w co col ra hi ?_ left right read,
    bsl_endpoint w col hp.1 hp.2.1 hm hr rp pt tr read last⟩
  rintro b u v l hb _ (⟨miss,uo⟩|⟨clean,bu⟩) mid hit
  · have vo := (mid.resolve_right (fun yes => miss yes.1)).2
    have lo := (hit.resolve_right (fun yes => miss yes.1)).2
    exact ⟨o,o,am_move w (am_zero_right w ra) am_refl (am_rev uo) am_refl,
      am_move w (am_zero_right w (cd_axis w hi)) am_refl (am_rev vo) am_refl,
      (rc_add_zero w am_refl).mpr (am_rev lo)⟩
  obtain ⟨d,pb,dl⟩ := (hit.resolve_left (fun no => no.1 clean)).2
  exact edge b d u v l hb (fun pb' => clean p hp pb' (cd_self w hp.1))
    pb bu (mid.resolve_left (fun no => no.1 clean)).2 dl

#print axioms BInFace
#print axioms bin_face_exists
#print axioms bin_face
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
