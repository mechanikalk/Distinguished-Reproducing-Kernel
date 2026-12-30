import BYhUnit
import BYhWindow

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

/-- Compare a fixed magnification of the square with the actual
    total at arbitrarily late endpoints. The multiplier k stays fixed. -/
def BYhSample (Q : X → X → Prop) (e o : X) (H : X → X → Prop) (k : X) : Prop :=
  ∀ d, rc_count Q e o d → ∃ n u s t, rc_count Q e o n ∧ ¬ SameRow Q n o ∧
    Within Q e o d n ∧ BOTotal Q e o H n u ∧ am_mul Q e o n n s ∧
    am_mul Q e o k s t ∧ Box Q e o u t

/-- Each orientation may use its own depth, bound and endpoints.
    The resulting window on G works in both orientations at once. -/
theorem byh_sides (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (test : ∀ p, (SameRow Q p e ∨ IntrinsicSum Q p e o) →
      ∃ j H k, Smaller Q e o i j ∧ BORepeat Q e o (BUCoeff Q e o A B h) j H ∧
        rc_count Q e o k ∧ ∀ d, rc_count Q e o d →
          ∃ n u y s t, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o d n ∧
            BOTotal Q e o H n u ∧ am_mul Q e o p u y ∧ am_mul Q e o n n s ∧
            am_mul Q e o k s t ∧ Within Q e o y t) :
    BYhWindow Q e o G := by
  refine byh_window w hA hB mask nh path ?_
  intro m b hm nm hb
  obtain ⟨p,sign,all⟩ := byh_orient w hA hB mask nh path hm nm hb
  obtain ⟨j,H,k,ij,other,hk,often⟩ := test p sign
  exact byf_stop w (all j H ij other) hk often

/-- Bounded observations on any one higher layer prevent the forced
    rise. Both tests must then pass together on the lower layer. -/
theorem byh_sample (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : Smaller Q e o i j) (other : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (hk : rc_count Q e o k) (bounded : BYhSample Q e o H k) :
    BYhWindow Q e o G := by
  refine byh_sides w hA hB mask nh path ?_
  intro p sign
  refine ⟨j,H,k,ij,other,hk,?_⟩
  intro d hd
  obtain ⟨n,u,s,t,hn,nz,dn,total,nn,ks,small⟩ := bounded d hd
  have pe : Box Q e o p e := by
    rcases sign with eq|neg
    · exact ⟨e,count_one w,bo_inside w,.inl eq⟩
    exact ⟨e,count_one w,bo_inside w,.inr (an_swap w neg)⟩
  obtain ⟨y,pu,_⟩ := am_total w (bx_box_axis w pe) u
  exact ⟨n,u,y,s,t,hn,nz,dn,total,pu,nn,ks,
    bk_upper w (bq_box_mul w pe small pu am_one_left)⟩

theorem byh_bound (w : rw_marked Q e o f M D P) (data : BOData Q e o H)
    (thin : BOThin Q e o H) : BYhSample Q e o H e := by
  have he := count_one w
  obtain ⟨b,hb,late⟩ := thin e he (am_one_live w)
  intro d hd
  obtain ⟨q,bq⟩ := (an_group w).reversible.toProbeSum.total b d
  obtain ⟨n,qn⟩ := (an_group w).reversible.toProbeSum.total q e
  have hq := count_add w hb hd bq
  have hn := rc_succ hq qn
  have nz := roc_live w hq qn
  obtain ⟨u,read⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
  obtain ⟨s,_,nn⟩ := cd_mul w hn hn
  exact ⟨n,u,s,s,hn,nz,within_trans w ⟨b,hb,an_swap w bq⟩ ⟨e,he,qn⟩,read,nn,am_one_left,
    late n u u s hn nz (within_trans w ⟨d,hd,bq⟩ ⟨e,he,qn⟩) read am_one_left nn⟩

#print axioms BYhSample
#print axioms byh_sides
#print axioms byh_sample
#print axioms byh_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
