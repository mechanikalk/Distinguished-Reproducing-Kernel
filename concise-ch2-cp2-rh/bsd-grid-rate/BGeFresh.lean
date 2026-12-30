import BGePrime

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

/-- Insert a previously absent prime. Every old pass supplies one pair
    p and d where d+1=p. Only the mask determines whether to use the
    extra pair p and N from the equation. -/
def BGeGain (Q : X → X → Prop) (e o A B h i p d q a b : X) (G : X → X → Prop) : Prop :=
  ∃ x y v u, rpow_at Q e o p i x ∧ rpow_at Q e o d i y ∧
    am_mul Q e o a x v ∧ am_mul Q e o b y u ∧
    (CountDvd Q e o p h → BGeRead Q e o (BFsInside Q e o q) G v u) ∧
    (¬ CountDvd Q e o p h → ∀ N r s, rc_count Q e o N → BUCount Q e o A B p N →
      am_mul Q e o v p r → am_mul Q e o N u s →
      BGeRead Q e o (BFsInside Q e o q) G r s)

theorem bge_fresh (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (ht : rc_count Q e o t) (pt : am_mul Q e o p t q)
    (miss : ¬ CountDvd Q e o p t) (hd : rc_count Q e o d) (de : IntrinsicSum Q d e p)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (rate : BGeRead Q e o (BFsInside Q e o t) G a b) :
    BGeGain Q e o A B h i p d q a b G := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have hq := count_mul w hp.1 ht pt
  have ok := bfs_inside w hq
  have stable := bfs_stable w hp hq ⟨t,ht,pt⟩
  obtain ⟨W,back,change⟩ := bge_shift w src path hp hd de ok stable
  obtain ⟨x,y,v,u,px,dy,ax,by',old⟩ := change a b ha hb
    (bge_agree w (bfs_keep w data (bfs_inside w ht)) (bfs_step w data hp ht pt miss) rate)
  have hv := count_mul w ha (bmo_count w hp.1 px) ax
  have hu := count_mul w hb (bmo_count w hd dy) by'
  exact ⟨x,y,v,u,px,dy,ax,by',
    fun hit => bge_omit w hA hB mask path hp ok back hit old,
    fun keep _ _ _ hN cnt vp Nu =>
      bge_prime w hA hB mask path hp ok stable back keep hN cnt hv hu Nu vp old⟩

#print axioms BGeGain
#print axioms bge_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
