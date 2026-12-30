import BXwExtract
import BHwLoss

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

/-- The jump of the original total and the count remaining on this grid
    give the charge a. Only the marks on the grid need to be decidable. -/
def BXwRead (Q : X → X → Prop) (e o A B p i a : X) (F G : X → X → Prop) : Prop :=
  (∀ t, BVMarked Q e o p F t ∨ ¬ BVMarked Q e o p F t) ∧
  BCeFit Q e o A B p i a F (BOTotal Q e o G)

theorem bxw_tally (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (obs : BXwRead Q e o A B p i a F G) : BCeTally Q e o A B p F a := by
  obtain ⟨b,_,⟨m,s,pp,read⟩,fit⟩ := bce_tally w hA hB mask hp ph obs.1
  exact ⟨m,s,pp,bce_read_move w read (am_rev ((fit i G path a).mp obs.2))⟩

theorem bxw_read (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h) (hp : CountPrime Q e o p)
    (ph : ¬ CountDvd Q e o p h) (wide : BCeWide Q e o r p)
    (list : BCuList Q e o A B a F) (inside : ∀ x y, F x y → BCeIn Q e o r x y)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BXwRead Q e o A B p i a F G := by
  obtain ⟨_,_,pp⟩ := cd_mul w hp.1 hp.1
  have kind := bce_candidates list inside
  obtain ⟨_,_,test⟩ := bce_marks w hr hp wide pp kind
  exact ⟨test,(bce_fit w hr ar br mask hp ph wide kind path).mpr (bcu_points w list)⟩

/-- Start with any bounded marking. It need not be a list of points.
    The scan recovers a complete list of its hits, ignoring all misses. -/
theorem bxw_old (w : rw_marked Q e o f M D P)
    (mask : BUMask Q e o A B h) (old : BUClosed Q e o A B C)
    (top : BHwMax Q e o A B p r) (hp : CountPrime Q e o p)
    (ph : ¬ CountDvd Q e o p h) (sr : Within Q e o s r)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (base : ∀ x y, F x y → BCeGate Q e o d s x y ∧ (BUPoint Q e o A B x y → C x))
    (obs : BXwRead Q e o A B p i a F G) :
    ∃ U, BCuList Q e o A B a U ∧ (∀ x y, U x y → C x) ∧
      (∀ x y, U x y → BCeGate Q e o d s x y) ∧
      (∀ x y, U x y → ∃ u v, F u v ∧ SameRow Q x u ∧ SameRow Q y v) ∧
      ∀ x y, F x y → BUPoint Q e o A B x y → U x y := by
  obtain ⟨hr,⟨ar,br,wide⟩,_⟩ := top
  have tally := bxw_tally w (be_integer w ar) (be_integer w br) mask hp ph path obs
  obtain ⟨U,list,cover,all⟩ := bxw_extract w hr ar br hp wide
    (fun x y xy => bce_extend w sr (base x y xy).1.1) tally
  refine ⟨U,list,?_,?_,cover,all⟩
  · intro x y xy
    obtain ⟨u,v,uv,xu,yv⟩ := cover x y xy
    exact old.2.1 u x ((base u v uv).2
      (bcu_move w (bcu_points w list x y xy) xu yv)) (am_rev xu)
  intro x y xy
  obtain ⟨u,v,uv,xu,yv⟩ := cover x y xy
  have gate := (base u v uv).1
  exact ⟨bce_move w gate.1 (am_rev xu) (am_rev yv),bpo_move w gate.2 (am_rev xu)⟩

#print axioms BXwRead
#print axioms bxw_tally
#print axioms bxw_read
#print axioms bxw_old
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
