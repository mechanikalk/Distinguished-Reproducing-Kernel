import OPFourthFive

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A proper hit has an outgoing prime edge. Its prime differs from
    every row whose edge test failed at that same hit. -/
theorem op_new_edge (w : rw_marked Q e o f M D P)
    (nn : ¬ SameRow Q n o) (hx : rc_count Q e o x)
    (xn : CountDvd Q e o x n) (diff : ¬ SameRow Q x n) :
    ∃ z, CountPrime Q e o z ∧ CountDvd Q e o z n ∧
      ∀ t, (¬ OPEdge Q e o t n x) → ¬ SameRow Q z t := by
  obtain ⟨k,hk,xk⟩ := xn
  have nk : ¬ SameRow Q k o := fun ko => nn ((am_zero w xk).mpr (.inr ko))
  have uk : ¬ SameRow Q k e := fun ke =>
    diff (am_congr w (am_one_right w (cd_axis w hx)) xk am_refl (am_rev ke))
  obtain ⟨z,hz,c,hc,zc⟩ := count_prime_factor w hk nk uk
  obtain ⟨y,_,xz⟩ := cd_mul w hx hz.1
  have yn : CountDvd Q e o y n := ⟨c,hc,am_compose w xz zc xk⟩
  have zx := aq_comm w xz (cd_axis w hz.1)
  exact ⟨z,hz,cd_trans w ⟨x,hx,zx⟩ yn,
    fun _ miss zt => miss ⟨y,am_move w zx zt am_refl am_refl,yn⟩⟩

/-- Each pass acts on the divisors retained by the preceding passes.
    Both earlier failed edge tests persist at every third-pass target.
    A final sum exceeding the endpoint forces a fourth prime divisor. -/
theorem op_three_passes (w : rw_marked Q e o f M D P)
    (read : DivisorRead Q e o n c s) (hp : CountPrime Q e o p)
    (hq : CountPrime Q e o q) (hr : CountPrime Q e o r) :
    ∃ u a v b y g i j k, rc_count Q e o u ∧ rc_count Q e o a ∧
      rc_count Q e o v ∧ rc_count Q e o b ∧ rc_count Q e o y ∧ rc_count Q e o g ∧
      IntrinsicSum Q u a s ∧ IntrinsicSum Q v b a ∧ IntrinsicSum Q y g b ∧
      am_mul Q e o p u i ∧ am_mul Q e o q v j ∧ am_mul Q e o r y k ∧
      Within Q e o i s ∧ Within Q e o j a ∧ Within Q e o k b ∧
      ((¬ Within Q e o g n) → ∃ z, CountPrime Q e o z ∧ CountDvd Q e o z n ∧
        (¬ SameRow Q z p) ∧ (¬ SameRow Q z q) ∧ ¬ SameRow Q z r) := by
  have hn := (count_read_counts w read.2).1
  obtain ⟨_,u,_,a,first,left,ua⟩ := op_partition w (U := OPEdge Q e o p n)
    (fun _ => op_edge_decide w hp.1 hn) read.2
  obtain ⟨_,v,_,b,second,rest,vb⟩ := op_partition w (U := OPEdge Q e o q n)
    (fun _ => op_edge_decide w hq.1 hn) left
  obtain ⟨_,y,_,g,third,last,yg⟩ := op_partition w (U := OPEdge Q e o r n)
    (fun _ => op_edge_decide w hr.1 hn) rest
  have hu := (count_read_counts w first).2.2
  have ha := (count_read_counts w left).2.2
  have hv := (count_read_counts w second).2.2
  have hb := (count_read_counts w rest).2.2
  have hy := (count_read_counts w third).2.2
  have hg := (count_read_counts w last).2.2
  obtain ⟨i,_,pu⟩ := cd_mul w hp.1 hu
  obtain ⟨j,_,qv⟩ := cd_mul w hq.1 hv
  obtain ⟨k,_,ry⟩ := cd_mul w hr.1 hy
  have bound := op_scaled w hp.1 hp.2.1
    (fun _ _ hx hit px => op_endpoint w hp.1 read.1 hx hit.2 px) first read.2 pu
  have ja : Within Q e o j a := by
    refine op_scaled w hq.1 hq.2.1 ?_ second left qv
    intro x t hx hit qt
    obtain ⟨tn,le⟩ := op_endpoint w hq.1 read.1 hx hit.2 qt
    exact ⟨⟨tn,op_square w hp.1 hq.1 hx hit.1.2 qt⟩,le⟩
  have kb : Within Q e o k b := by
    refine op_scaled w hr.1 hr.2.1 ?_ third rest ry
    intro x t hx hit rt
    obtain ⟨tn,le⟩ := op_endpoint w hr.1 read.1 hx hit.2 rt
    exact ⟨⟨⟨tn,op_square w hp.1 hr.1 hx hit.1.1.2 rt⟩,
      op_square w hq.1 hr.1 hx hit.1.2 rt⟩,le⟩
  refine ⟨u,a,v,b,y,g,i,j,k,hu,ha,hv,hb,hy,hg,ua,vb,yg,pu,qv,ry,bound,ja,kb,?_⟩
  intro large
  obtain ⟨x,hx,⟨⟨⟨xn,mp⟩,mq⟩,mr⟩,diff⟩ := op_interior w last large
  obtain ⟨z,hz,zn,away⟩ := op_new_edge w read.1 hx xn diff
  exact ⟨z,hz,zn,away p mp,away q mq,away r mr⟩

#print axioms op_new_edge
#print axioms op_three_passes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
