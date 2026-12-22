import OPForkFactors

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


/-- All prime divisors of this norm have already appeared at
    earlier even inputs. All turns miss a first encounter. -/
def OPForkHistory (Q : X → X → Prop) (e o d x n : X) : Prop :=
  (∀ p, CountPrime Q e o p → CountDvd Q e o p n → Within Q e o p x ∧
    ∃ y c s, rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o y x ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o p s) ∧
  ∀ i p, Turn Q e o i → ¬ OPFirstRow Q e o i x p

/-- A larger even root cannot have a first mark. Any such
    mark also divides the norm of the earlier even root. -/
theorem op_fork_history (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) (ne : ¬ SameRow Q m e)
    (hx : OPForkRoot Q e o m x) (hy : OPForkRoot Q e o m y)
    (dx : CountDvd Q e o d x) (dy : CountDvd Q e o d y)
    (xy : Smaller Q e o x y) (yy : am_mul Q e o y y a) (ae : IntrinsicSum Q a e n) :
    OPForkHistory Q e o d y n := by
  have low : ∀ p, CountPrime Q e o p → CountDvd Q e o p n → Within Q e o p y := by
    intro p hp pn
    refine (op_bound w hp.1 hy.1).resolve_right ?_
    intro yp
    have pm := op_fork_mark w hm ne hy hp yp yy ae pn
    obtain ⟨g,hg,ng,xg⟩ := xy
    have xp := op_limit_strict w hx.1 hp.1 ⟨g,hg,xg⟩ yp
    obtain ⟨b,l,xx,be,ml⟩ := hx.2.2
    have eq := op_fork_rare w two hm ne hx hy dx dy hp xp xx be (cd_trans w pm ml) hp yp yy ae pn
    exact read_no_back w ⟨g,hg,ng,xg⟩ ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩
  refine ⟨fun p hp pn => ⟨low p hp pn,(op_earlier w two hy.1 dy yy ae hp pn).mp (low p hp pn)⟩,?_⟩
  intro i p hi first
  obtain ⟨hp,yp,pn⟩ := (op_first_row_test w hi two hy.1 dy yy ae).mp first
  exact read_no_back w yp (low p hp pn)

/-- Each norm divisible by a simultaneous contact inherits
    the very same prime witnesses, one for every selected mark. -/
theorem op_fork_pass {S : X → Prop} (w : rw_marked Q e o f M D P)
    (hit : OPDivisorContact Q e o d b S m) (mn : CountDvd Q e o m n) :
    OPDivisorContact Q e o d b S n := by
  intro p q sp pq
  obtain ⟨c,hc,cq,cm⟩ := hit p q sp pq
  exact ⟨c,hc,cq,cd_trans w cm mn⟩

#print axioms OPForkHistory
#print axioms op_fork_history
#print axioms op_fork_pass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
