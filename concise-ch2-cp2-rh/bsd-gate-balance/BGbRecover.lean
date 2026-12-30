import BGbGate
import BGbScale
import BGbForward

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

/-- Fading supplies the complementary observation at the true count. -/
theorem bgb_observe (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m) (fade : BOFades Q e o (BUCoeff Q e o A B h) j)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h)
    (hd : rc_count Q e o d) (de : IntrinsicSum Q d e p)
    (pv : rpow_at Q e o p j v) (dy : rpow_at Q e o d i y)
    (hN : rc_count Q e o N) (nN : ¬ SameRow Q N o) (grid : BUCount Q e o A B p N)
    (Ny : am_mul Q e o N y u) :
    BGbCheck Q e o m v u (BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G)) := by
  obtain ⟨hm,nm⟩ := bgb_size w eight
  obtain ⟨hv,_,_,_,hu,nu⟩ := bgb_live w hp hd de pv dy hN nN Ny
  have src := (bu_reading w hA hB mask).1
  have ok := bfs_inside w hp.1
  have out := bo_repeat_data w (bfs_keep w (bo_layer w src path).2 (bfs_neg ok))
  have left := bge_single w hA hB mask path ij hp ph hd de pv dy hN grid Ny
  obtain ⟨c,vc⟩ := (an_group w).reversible.onto v o
  have right := (bge_layer w src path ij ok hv hu nu left vc).mp fade
  exact bgb_forward w out hm hu hv nm vc right

theorem bgb_true (w : rw_marked Q e o f M D P)
    (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) j)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h) (split : BGbSplit Q e o A B p l F) : BGbAt Q e o A B i j m l p F G := by
  have hA := be_integer w ar
  have hB := be_integer w br
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  obtain ⟨a,s,d,N,read,_,ae,dl,grid,hN,nN⟩ := split
  obtain ⟨f',hf,fe⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨v,_,pv,_⟩ := rpow_total w (cd_axis w hp.1) (rc_succ hi ij)
  obtain ⟨y,_,fy,_⟩ := rpow_total w (cd_axis w hf) hi
  obtain ⟨u,_,Ny⟩ := cd_mul w hN (bmo_count w hf fy)
  exact ⟨a,s,d,N,f',y,v,u,read,ae,dl,hf,fe,fy,pv,Ny,
    bgb_observe w hA hB mask path ij eight fade hp ph hf fe pv fy hN nN grid Ny⟩

#print axioms bgb_observe
#print axioms bgb_true
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
