import NativeRoleContact
import NativeRoleAction
import NativeRoleTwinPair

/-! The occurrence condition acts before the choice of return rule. It has equivalent formulations as a local or a global reversal. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem Expansion.order_iff (g : Expansion Q K e f o B) (y : X) :
    Abelian Q e f ↔ ∀ z, K o y z → z=e := by
  apply (panel_pin_iff g.spine).symm.trans
  exact ⟨fun v z k => v z ((g.origin_loop y z).mp k),
    fun v z k => v z ((g.origin_loop y z).mpr k)⟩

theorem Expansion.recognized_pair (g : Expansion Q K e f o B) :
    Recognized K Q ↔ PairReversal Q e :=
  g.recognized_iff.trans ((unit_reversal_iff g.spine).symm.trans
    (pair_reversal_iff g.spine g.contact).symm)

theorem Expansion.recognized_motion (g : Expansion Q K e f o B) :
    Recognized K Q ↔ UnitReversal Q e :=
  g.recognized_iff.trans (unit_reversal_iff g.spine).symm

theorem Expansion.global_recognized (g : Expansion Q K e f o B)
    (m : RoleAction K) : Recognized K Q := by
  apply g.recognizes
  intro x y r z
  exact (g.edges x z).trans ((m.edges r z).trans (g.edges y z).symm)

theorem Expansion.independent_recognized (g : Expansion Q K e f o B)
    (m : IndependentAction K) : Recognized K Q :=
  g.global_recognized (independent_action_iff.mp m)

theorem Expansion.one_cell (g : Expansion Q K e f o B) (hit : K x y z) (nz : ¬ Origin Q z)
    (only : ∀ v, K x y v → SameRow Q v z) : Recognized K Q := by
  apply g.recognized_iff.mpr
  have r := g.label_axis (z:=z) ⟨x,y,hit⟩
  apply pin_at_abelian g.spine r nz
  exact fun v loop => g.spine.axis r (only v (g.extend hit loop))

theorem Expansion.failure (g : Expansion Q K e f o B) (bad : ¬ Recognized K Q)
    (hit : Q a b) (u : LabelUse K b) :
    ¬ ∀ z, CoLabel K b z → Q a z :=
  fun t => bad ⟨a,b,hit,u,t⟩

#print axioms Expansion.order_iff
#print axioms Expansion.recognized_pair
#print axioms Expansion.recognized_motion
#print axioms Expansion.global_recognized
#print axioms Expansion.independent_recognized
#print axioms Expansion.one_cell
#print axioms Expansion.failure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
