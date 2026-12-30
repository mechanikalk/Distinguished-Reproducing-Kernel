import BYbChoose
import BYbSign

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f m k l h b β z : X} {F : X → X → Prop}

/-- At a peak of the magnitude sum, the strict comparison forces a
    signed spike at that very endpoint. The other branch already
    supplies a small signed total beyond the chosen cutoff. -/
theorem byb_mass (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (_hm : rc_count Q e o m) (hk : rc_count Q e o k)
    (mk : am_mul Q e o m k l) (joint : BMcJoint Q e o F h l)
    (hβ : rc_count Q e o β) (bβ : Within Q e o b β)
    (hz : Aligned Q e z) (cap : Box Q e o z m)
    (dom : ∀ n x a y, rc_count Q e o n → Within Q e o β n → BOTotal Q e o F n x →
      BOTotal Q e o (BSmSize Q e o F) n a → am_mul Q e o z x y →
      Smaller Q e o a y ∨ BYbSmall Q e o F m b) :
    BYbSmall Q e o F m b ∨ BXqSpike Q e o F k b := by
  obtain ⟨n,a,_,_,r,u,v,hn,nn,βn,loss,sq,lr,ur,va,_⟩ := joint.1 β hβ
  obtain ⟨x,total⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
  obtain ⟨y,zx,_⟩ := am_total w hz x
  rcases dom n x a y hn βn total loss.1 zx with high|small
  · have hr := count_mul w hn hn sq
    obtain ⟨q,_,kr⟩ := cd_mul w hk hr
    refine .inr ⟨n,x,r,q,hn,nn,within_trans w bβ βn,total,sq,kr,?_⟩
    intro box
    have yu := bk_upper w (bq_box_mul w cap box zx (bhc_assoc w mk kr lr))
    exact read_no_back w high (within_trans w yu (within_trans w ⟨r,hr,ur⟩ va))
  exact .inl small

#print axioms byb_mass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
