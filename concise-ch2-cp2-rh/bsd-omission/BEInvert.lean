import BEReverse
import BEForward
import BETrace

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

theorem be_integer (w : rw_marked Q e o f M D P)
    (box : Box Q e o a p) : Whole Q e o a := by
  obtain ⟨u,hu,_,au|ua⟩ := box
  · exact .inl (count_move w hu (am_rev au))
  exact .inr ⟨u,hu,ua⟩

/-- The reverse comparison uses both signs of the same column. This
    avoids assuming a strict inequality for the original prime trace. -/
theorem be_invert (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e b) (odd : ¬ SameRow Q p b)
    (box : Box Q e o a p) (rel : BEFilter Q e o p a F G) :
    BOThin Q e o F ↔ BOThin Q e o G := by
  have ha := be_integer w box
  refine ⟨be_forward w data out hp.1 hp.2.1 ha box rel,?_⟩
  intro thin
  obtain ⟨m,c,d,u,H,pp,hd,db,bound,au,src,first,second⟩ :=
    be_trace w data out hp two odd box rel
  have goal := be_forward w out src hp.1 hp.2.1 (whole_neg w ha au) (be_neg w au box) first thin
  have ne : ¬ SameRow Q m e := fun me => hp.2.2.1
    (factor_one w hp.1 hp.1 (am_move w pp am_refl am_refl me)).1
  exact be_reverse w data src (count_mul w hp.1 hp.1 pp) (aq_live w pp hp.2.1 hp.2.1)
    ne (be_integer w bound) second hd two db bound goal

theorem be_walk (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (out : BOData Q e o G) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (ha : Whole Q e o a) (rel : BEFilter Q e o p a F G)
    (path : BORepeat Q e o F j H) :
    ∃ I, BORepeat Q e o G j I ∧ BEFilter Q e o p a H I := by
  refine (path (fun i R => BOData Q e o R ∧ ∃ S,
    BORepeat Q e o G i S ∧ BEFilter Q e o p a R S)
    (fun _ io => ⟨data,G,bo_begin io,rel⟩) ?_).2
  rintro _ _ R ⟨src,S,prev,old⟩ step
  exact ⟨bo_repeat_data w src,_,bo_more prev step,
    be_pass w src (bo_layer w out prev).2 hp np ha old⟩

theorem be_fades (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e b) (odd : ¬ SameRow Q p b)
    (box : Box Q e o a p) (rel : BEFilter Q e o p a F G) (j : X) :
    BOFades Q e o F j ↔ BOFades Q e o G j := by
  have ha := be_integer w box
  constructor
  · rintro ⟨H,path,small⟩
    obtain ⟨I,back,lifted⟩ := be_walk w data out hp.1 hp.2.1 ha rel path
    exact ⟨I,back,(be_invert w (bo_layer w data path).2 (bo_layer w out back).2
      hp two odd box lifted).mp small⟩
  intro fade
  obtain ⟨R,route,thin⟩ := fade
  obtain ⟨H,path⟩ := bo_supply (F:=F) (bo_layer w out route).1
  obtain ⟨I,back,lifted⟩ := be_walk w data out hp.1 hp.2.1 ha rel path
  have same : BOAgree Q e o G G := fun x _ _ hx nx => out.2.2 x x _ _ hx nx am_refl
  have small := (bo_replace w out out same back am_refl).mp ⟨R,route,thin⟩
  exact ⟨H,path,(be_invert w (bo_layer w data path).2 (bo_layer w out back).2
    hp two odd box lifted).mpr small⟩

#print axioms be_integer
#print axioms be_invert
#print axioms be_walk
#print axioms be_fades
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
