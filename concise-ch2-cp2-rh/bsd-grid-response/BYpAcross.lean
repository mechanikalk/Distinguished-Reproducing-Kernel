import BYpWindow
import BYpQuiet
import BYpDirect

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

/-- One index in each interval works for every bounded query family.
    Pick the family bound before excluding primes. No loss of a rational
    point is needed for the unrestricted test to have a witness. -/
def BYpAcross (Q : X → X → Prop) (e o A B i : X) (F G : X → X → Prop) (l : X) : Prop :=
  ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
    ∃ a b, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ Within Q e o n a ∧
      am_mul Q e o l n b ∧ Within Q e o a b ∧
      ∀ r, rc_count Q e o r → BVOutside Q e o (fun p =>
        ∃ N v k, BYpRead Q e o A B p i F G a N v k ∧
          (∃ x y, BYpHit Q e o A B p i F G N v k x y) ∧
          ∀ T z, BZkRead Q e o r T (fun x y => F x y ∨ BYpHit Q e o A B p i F G N v k x y) z ↔
            BZkRead Q e o r T (BUPoint Q e o A B) z)

theorem byp_across (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (pick : BVPick Q e o A B j C F)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (growth : BYpGrowth Q e o q G l) : BYpAcross Q e o A B i F G l := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have marks := bsg_marks w pick
  obtain ⟨s,hs,as',bs,all⟩ := bce_cover w hA hB marks
  intro n hn nn
  obtain ⟨a,u,b,_,d,ha,na,nA,orig,big,ln,_,db,ad,_⟩ :=
    growth n e e hn nn (count_one w) am_one_left (be_pos w hn nn)
  have hu := bo_signed w (bo_sum_data w data) orig
  obtain ⟨k,hk,aa⟩ := cd_mul w ha ha
  refine ⟨a,b,ha,na,nA,ln,within_trans w ad db,?_⟩
  intro r hr
  obtain ⟨t,ht,rt,st⟩ := bzk_gather w hr hs
  have list := bce_candidates marks (fun x y xy => bce_extend w st (all x y xy))
  refine bv_map (bv_join w (bce_after w hk) (bv_join w (bce_wide w ht)
    (byp_room w hA hB mask nh pick))) ?_
  rintro p hp ⟨⟨g,hg,_,kg⟩,wide,m,c,s',t',x,y,pp,scan,cell,seen⟩
  obtain ⟨N,v,δ,read,atp,pu,test⟩ := byp_read w data hi hp pp scan cell seen ha na aa orig
  have large : ¬ Box Q e o δ k := fun small =>
    big (be_drop w hp.1 hp.2.1 (count_one w) hu pu (am_one_right w (cd_axis w hp.1))
      (be_extent w ⟨g,hg,kg⟩ small))
  refine ⟨N,v,k,read,⟨x,y,test large⟩,?_⟩
  have eq := byp_hit w data hi marks ht (be_extent w st as') (be_extent w st bs)
    list hp wide read.1 read.2.1 read.2.2.2.2.2 hk atp large
  exact fun _ _ => ⟨bzk_extend w (bo_inside w) (fun _ _ h => (eq _ _ (bce_extend w rt h)).mp),
    bzk_extend w (bo_inside w) (fun _ _ h => (eq _ _ (bce_extend w rt h)).mpr)⟩

#print axioms BYpAcross
#print axioms byp_across
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
