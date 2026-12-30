import BFsSum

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

/-- At a prime the same second difference admits exactly the same
    ordered selections, with their original span and marks. -/
theorem bfs_grid (w : rw_marked Q e o f M D P)
    (src : BOData Q e o G) (out : BOData Q e o W)
    (hp : CountPrime Q e o p) (agree : ∀ x y, G p x → W p y → SameRow Q x y)
    (test : BGdTest Q e o f K L A B p (BOTotal Q e o G) C F) :
    BGdTest Q e o f K L A B p (BOTotal Q e o W) C F := by
  obtain ⟨T,m,a,s,v,ok,first,ret,path,read,jump,av⟩ := test
  obtain ⟨x,gx⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨y,wy⟩ := out.1 p hp.1 hp.2.1
  exact ⟨T,m,a,s,v,ok,first,ret,path,read,(bgd_jump w out hp wy).mpr
    (am_trans (am_rev (agree x y gx wy)) ((bgd_jump w src hp gx).mp jump)),av⟩

/-- One surviving grid is enough for the reverse implication. The
    forward direction can avoid every prime direction dividing t. -/
theorem bfs_rank (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (out : BOData Q e o W)
    (agree : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
      ∀ x y, G p x → W p y → SameRow Q x y) :
    BUIndependent Q e o A B i ↔
      ∃ p C F, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
        BGdTest Q e o f K L A B p (BOTotal Q e o W) C F := by
  have src := (bo_layer w (bu_reading w hA hB mask).1 path).2
  constructor
  · rintro ⟨C,chain⟩
    obtain ⟨F,pick⟩ := bv_pick chain
    obtain ⟨p,_,hp,_,pt,ph,test⟩ := bv_witness w
      (bv_join w (bv_keep ht nt) (bgd_all w sol ee kc lc hA hB mask nh path pick))
    exact ⟨p,C,F,hp,pt,ph,bfs_grid w src out hp (agree p hp pt) test⟩
  rintro ⟨p,C,F,hp,pt,ph,test⟩
  have old := bfs_grid w out src hp
    (fun y x wy gx => am_rev (agree p hp pt x y gx wy)) test
  exact ⟨C,(bv_forget w (bgd_one w sol ee kc lc hA hB mask path hp ph old)).1⟩

/-- The complementary row retains every entry at a fresh prime. -/
theorem bfs_fresh (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hp : CountPrime Q e o p) (miss : ¬ CountDvd Q e o p t)
    (gx : G p x) (wy : BFsKeep Q o (fun n => ¬ BFsInside Q e o t n) G p y) :
    SameRow Q x y := by
  have no : ¬ BFsInside Q e o t p := fun hit => miss (hit p hp (cd_self w hp.1))
  exact data.2.2 p p x y hp.1 hp.2.1 am_refl gx (wy.resolve_right (fun bad => bad.1 no)).2

#print axioms bfs_grid
#print axioms bfs_rank
#print axioms bfs_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
