import BOrLoss
import BOrAvoid
import BOrSupply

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

/-- One fixed list and its actual layer. For every sufficiently
    late ordinate there is a remaining hit at arbitrarily late
    retained primes. The column and both jumps use that same prime. -/
theorem bor_access (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (list : BVList Q e o A B i F) :
    ∃ b, rc_count Q e o b ∧ ∀ c d, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → rc_count Q e o d →
      ∃ p a n, ¬ Within Q e o p d ∧ BOrLoss Q e o A B h F G c p a n := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have cols := bsp_marked w hA hB mask nh path list
  obtain ⟨b,hb,late⟩ := bor_avoid w list
  refine ⟨b,hb,?_⟩
  intro c d hc nc bc hd
  obtain ⟨j,hj,nj,all⟩ := bv_join w (late c hc nc bc) cols
  obtain ⟨m,hm,both⟩ := bb_middle_after w hj hd
  obtain ⟨jm,dm,_⟩ := both m (bo_inside w)
  obtain ⟨p,t,n,a,hp,_,pm,cell,nt,div,hit,cp⟩ := bor_supply w hA hB mask nh c m hc hm
  obtain ⟨miss,col⟩ := all p hp (fun pj => pm (within_trans w (divisor_within w hp.1 nj pj) jm))
  exact ⟨p,a,n,fun pd => pm (within_trans w pd dm),
    bor_loss w data one hp col nt div cp ⟨hit,miss t a cell⟩⟩

#print axioms bor_access
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
