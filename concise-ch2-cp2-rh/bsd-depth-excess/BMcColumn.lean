import BMcGain
import BMcSize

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
variable {E₀ : X → Prop}

/-- Only the two entries at p and its square enter the comparison. -/
def BMcColumn (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (p : X) : Prop :=
  ∀ r, rc_count Q e o r → IntrinsicSum Q r e p →
    ∃ q b v a j k, am_mul Q e o p p q ∧ BSmSize Q e o G p b ∧ BSmSize Q e o G q v ∧
      am_mul Q e o p b a ∧ IntrinsicSum Q a v j ∧ IntrinsicSum Q q j k ∧
      ∀ h g A B i l, am_mul Q e o r k h → am_mul Q e o p q g →
        am_mul Q e o h h A → am_mul Q e o g g B →
        am_mul Q e o r A i → am_mul Q e o p B l → Within Q e o l i

theorem bmc_column (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ n, rc_count Q e o n ∧ ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      Within Q e o n p → (∀ x, G p x → ¬ SameRow Q x o) → BMcColumn Q e o G p := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨J,hJ,ii⟩ := cd_mul w hi hi
  obtain ⟨a,ij⟩ := plus i J
  obtain ⟨d,ad⟩ := plus a e
  have hd := rc_succ (count_add w hi hJ ij) ad
  obtain ⟨a₀,d1⟩ := plus d e
  obtain ⟨b₀,d2⟩ := plus a₀ e
  obtain ⟨l,d3⟩ := plus b₀ e
  have hl := rc_succ (rc_succ (rc_succ hd d1) d2) d3
  obtain ⟨n,ll⟩ := plus l l
  refine ⟨n,count_add w hl hl ll,?_⟩
  intro p hp keep np live r hr rp
  have dl := within_trans w ⟨e,count_one w,d1⟩
    (within_trans w ⟨e,count_one w,d2⟩ ⟨e,count_one w,d3⟩)
  obtain ⟨c,hc,dc⟩ := within_trans w dl (within_trans w ⟨l,hl,ll⟩ np)
  obtain ⟨q,hq,pp⟩ := cd_mul w hp.1 hp.1
  have size := bmag_size_data w data
  obtain ⟨b,prime⟩ := size.1 p hp.1 hp.2.1
  obtain ⟨v,square⟩ := size.1 q hq (aq_live w pp hp.2.1 hp.2.1)
  have nb : ¬ SameRow Q b o := by
    obtain ⟨x,px,bx⟩ := prime.2
    intro zero
    apply live x px
    rcases bx with xb|sum
    · exact am_trans xb zero
    · exact (rc_add_zero w zero).mp (an_swap w sum)
  obtain ⟨u,hu,pb⟩ := cd_mul w hp.1 prime.1
  obtain ⟨j,uv⟩ := plus u v
  obtain ⟨k,qj⟩ := plus q j
  obtain ⟨z,pc⟩ := plus p c
  have zj := bmc_size w hA hB mask path hp keep pp ii ij ad hc (an_swap w dc)
    prime nb square pb uv pc
  refine ⟨q,b,v,u,j,k,pp,prime,square,pb,uv,qj,?_⟩
  intro _ _ _ _ _ _ rk pq uu vv rx py
  exact bmc_gain w hr rp hd hc (an_swap w dc) pc (count_add w hu square.1 uv) zj
    pp qj d1 d2 d3 ll np rk pq uu vv rx py

#print axioms BMcColumn
#print axioms bmc_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
