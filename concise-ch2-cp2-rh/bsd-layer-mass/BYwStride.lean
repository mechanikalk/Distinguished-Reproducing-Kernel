import BYvModel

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Fix the spacing before choosing the endpoint. A missed prime
    cannot divide either fixed parameter and must exceed (J+1)².
    Its actual root then lies in the interval cleared by E. -/
theorem byw_stride (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (hJ : rc_count Q e o J) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) :
    ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧ Within Q e o x s ∧ CountDvd Q e o t s ∧
      ∀ u E, rc_count Q e o u →
        (∀ j, rc_count Q e o j → ¬ SameRow Q j o → Within Q e o j u → CountDvd Q e o j E) →
        ∀ p j, CountPrime Q e o p → Within Q e o p u → ¬ CountDvd Q e o p s →
          BWnRoot Q e o p j → ¬ CountDvd Q e o p h ∧ ¬ CountDvd Q e o p q ∧
            Smaller Q e o J j ∧ CountDvd Q e o j E := by
  obtain ⟨i,Ji⟩ := (an_group w).reversible.toProbeSum.total J e
  have hi := rc_succ hJ Ji
  obtain ⟨v,hv,ii⟩ := cd_mul w hi hi
  obtain ⟨a,ha,th⟩ := bb_middle_after w ht hh
  obtain ⟨b,hb,qx⟩ := bb_middle_after w hq hx
  obtain ⟨c,hc,ab⟩ := bb_middle_after w ha hb
  obtain ⟨d,hd,cv⟩ := bb_middle_after w hc hv
  obtain ⟨cd,vd,_⟩ := cv d (bo_inside w)
  obtain ⟨ad,bd,_⟩ := ab d cd
  obtain ⟨td,hd',_⟩ := th d ad
  obtain ⟨qd,xd,_⟩ := qx d bd
  obtain ⟨s,hs,ns,all⟩ := count_common_multiple w hd
  refine ⟨s,hs,ns,divisor_within w hx ns (all x hx nx xd),all t ht nt td,?_⟩
  intro u E _ clear p j hp pu miss root
  have vp := (bds_bound w (.inl hp.1) hv).resolve_right
    (fun pv => miss (all p hp.1 hp.2.1 (within_trans w pv vd)))
  obtain ⟨r,hr,_,vr⟩ := vp
  have ij := root.2.2 i v hi ii ⟨r,hr,vr⟩
  have gt := (bds_bound w (.inl root.1) hJ).resolve_right
    (fun jJ => read_no_back w ⟨e,count_one w,am_one_live w,Ji⟩ (within_trans w ij jJ))
  have nj : ¬ SameRow Q j o := fun jo =>
    read_no_back w gt ⟨J,hJ,an_swap w ((rc_add_zero w jo).mpr am_refl)⟩
  obtain ⟨_,jj,jp⟩ := root.2.1
  exact ⟨fun ph => miss (cd_trans w ph (all h hh nh hd')),
    fun pq => miss (cd_trans w pq (all q hq nq qd)),gt,
    clear j root.1 nj (within_trans w (count_square_bound w root.1 jj) (within_trans w jp pu))⟩

#print axioms byw_stride
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
