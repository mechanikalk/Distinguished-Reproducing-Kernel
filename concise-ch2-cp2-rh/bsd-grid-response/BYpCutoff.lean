import BYpQuiet
import BYpGrowth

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

/-- One exclusion for a marked family suffices at every scale. If
    k² ≤ n and (l n)² ≤ p k, the very response used by the fading test
    occurs between n and l n. Hence no quiet tail starts by n. -/
def BYpCutoff (Q : X → X → Prop) (e o A B i : X) (F G : X → X → Prop) (l : X) : Prop :=
  BVOutside Q e o (fun p => ∀ n k m b d t,
    rc_count Q e o n → ¬ SameRow Q n o → rc_count Q e o k →
    am_mul Q e o k k m → Within Q e o m n → am_mul Q e o l n b →
    am_mul Q e o b b d → am_mul Q e o p k t → Within Q e o d t →
      ∃ a N v r x y, rc_count Q e o a ∧ ¬ SameRow Q a o ∧
        Within Q e o n a ∧ Within Q e o a b ∧
        BYpRead Q e o A B p i F G a N v r ∧ BYpHit Q e o A B p i F G N v r x y)

theorem byp_cutoff (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (pick : BVPick Q e o A B j C F)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hl : rc_count Q e o l) (growth : BYpGrowth Q e o q G l) :
    BYpCutoff Q e o A B i F G l := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  refine bv_map (byp_room w hA hB mask nh pick) ?_
  rintro p hp ⟨g,c,s,u,x,y,pp,scan,cell,seen⟩ n k m b d t hn nn hk kk mn ln bb pk dt
  obtain ⟨a,z,l',_,f',ha,na,nA,orig,big,ln',_,fl,af,_⟩ := growth n k m hn nn hk kk mn
  have ab : Within Q e o a b := by
    obtain ⟨j,hj,aj⟩ := within_trans w af fl
    exact ⟨j,hj,(ag_rows w am_refl am_refl (am_congr w ln' ln am_refl am_refl)).mp aj⟩
  obtain ⟨r,_,aa⟩ := cd_mul w ha ha
  have rt := within_trans w (be_both w ha (count_mul w hl hn ln) ab aa bb) dt
  obtain ⟨N,v,δ,read,_,pz,test⟩ := byp_read w data hi hp pp scan cell seen ha na aa orig
  have hz := bo_signed w (bo_sum_data w data) orig
  exact ⟨a,N,v,r,x,y,ha,na,nA,ab,read,test (fun small =>
    big (be_drop w hp.1 hp.2.1 hk hz pz pk (be_extent w rt small)))⟩

#print axioms BYpCutoff
#print axioms byp_cutoff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
