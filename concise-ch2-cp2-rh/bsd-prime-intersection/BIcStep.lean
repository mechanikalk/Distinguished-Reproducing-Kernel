import BIcLayer
import BIcDelta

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

/-- The new signed contribution only uses the old one through n/p.
    The same factor d/s works at every depth of the original equation. -/
theorem bic_step (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (ds : IntrinsicSum Q d e s)
    (gap : BMvGap Q e o A B h d s t)
    (hu : rc_count Q e o u) (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p t)
    (fresh : ¬ CountDvd Q e o p u) (pu : am_mul Q e o p u v)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (sk : am_mul Q e o s k j) (dr : am_mul Q e o d r l)
    (hn : rc_count Q e o n)
    (more : BORepeat Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) i H)
    (earlier : ∀ G, BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i G →
      ∀ m x q, rc_count Q e o m → am_mul Q e o p m q → Within Q e o q n →
        BOTotal Q e o G m x → BEBox Q e o k r m x)
    (read : BOTotal Q e o H n z) : BEBox Q e o j l n z := by
  rcases hs_row_cases w n o with no|nn
  · exact be_blank w (count_mul w (rc_succ hd ds) hk sk) (count_mul w hd hr dr) no read
  have data := bu_data w (bu_law w hA hB hh)
  have hi := (bo_layer w (bfs_keep w data (bic_test w (count_mul w hp.1 hu pu))) more).1
  obtain ⟨G,orig⟩ := bo_supply (F:=BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) hi
  obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨keep,rate⟩ := gap p hp pt
  obtain ⟨c,b,x,y,hc,box,ce,sb,dp,save⟩ := rate a pa
  obtain ⟨I,left,right,rel,add⟩ := bic_layer w hA hB hh hu hp fresh keep pu pa orig more
  obtain ⟨X',total⟩ := (bo_sum_data w (bo_sum_data w left)).1 n hn nn
  obtain ⟨Y',cut⟩ := (bo_sum_data w (bo_sum_data w right)).1 n hn nn
  exact bic_delta w left right hp (data.2.1 p a hp.1 hp.2.1 pa) rel hd ds hc box ce sb dp
    save hk hr sk dr hn nn (earlier G orig) total cut (add n X' Y' z hn total cut read)

#print axioms bic_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
