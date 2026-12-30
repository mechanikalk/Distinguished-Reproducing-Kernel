import BYeScan
import BDsHarmonic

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

/-- The previous index already reaches at least half the returned
    square. The actual hit occurs at the following index. -/
def BYeHigh (Q : X → X → Prop) (e o m t : X) : Prop :=
  ∃ n d, rc_count Q e o n ∧ IntrinsicSum Q n e t ∧
    IntrinsicSum Q n n d ∧ Within Q e o m d ∧ Within Q e o t m

/-- Opposite ordinates force one of the two hits into the upper half. -/
theorem bye_half (w : rw_marked Q e o f M D P)
    (pp : am_mul Q e o p p m) (it : IntrinsicSum Q i e t) (js : IntrinsicSum Q j e s)
    (left : CountDivision Q e o p i b a) (right : CountDivision Q e o p j r a)
    (br : IntrinsicSum Q b r p) (tm : Within Q e o t m) (sm : Within Q e o s m) :
    BYeHigh Q e o m t ∨ BYeHigh Q e o m s := by
  obtain ⟨hb,ha,_,x,pb,xa⟩ := left
  obtain ⟨hr,_,_,y,pr,ya⟩ := right
  have hp := count_add w hb hr br
  have hi := count_add w (count_mul w hp hb pb) ha xa
  have hj := count_add w (count_mul w hp hr pr) ha ya
  obtain ⟨z,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have mz := bds_harmonic_add w ⟨a,ha,xa⟩ ⟨a,ha,ya⟩ (ag_distrib w br pb pr pp) ij
  obtain ⟨u,hu,iu|ju⟩ := rc_distance w hi hj
  · obtain ⟨d,jj⟩ := (an_group w).reversible.toProbeSum.total j j
    exact .inr ⟨j,d,hj,js,jj,within_trans w mz
      (bds_harmonic_add w ⟨u,hu,iu⟩ (bo_inside w) ij jj),sm⟩
  obtain ⟨d,ii⟩ := (an_group w).reversible.toProbeSum.total i i
  exact .inl ⟨i,d,hi,it,ii,within_trans w mz
    (bds_harmonic_add w (bo_inside w) ⟨u,hu,ju⟩ ij ii),tm⟩

/-- No estimate on the curve or its totals enters this strict bound. -/
theorem bye_large (w : rw_marked Q e o f M D P)
    (high : BYeHigh Q e o m t)
    (rr : IntrinsicSum Q r r s) (sm : Within Q e o s m) : ¬ Box Q e o t r := by
  rintro bound
  obtain ⟨n,d,hn,nt,nn,md,_⟩ := high
  have tr := bk_upper w bound
  have nr := within_trans w ⟨e,count_one w,nt⟩ tr
  obtain ⟨u,tn⟩ := (an_group w).reversible.toProbeSum.total t n
  have du := bp_swap w nt tn nn
  exact read_no_back w ⟨e,count_one w,am_one_live w,du⟩
    (within_trans w (bds_harmonic_add w tr nr tn rr) (within_trans w sm md))

#print axioms BYeHigh
#print axioms bye_half
#print axioms bye_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
