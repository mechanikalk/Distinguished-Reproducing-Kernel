import NativeTranslationGeometry
import NativeTranslationOps

/-! The decoder quantifies over all passing frames on the incidence recovered from the sole input graph. Each frame gives the same operations. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Redraw (A : X → X → X → Prop)
    (op : (X → X → Prop) → X → X → X → X → X → X → Prop) (x y z : X) :=
  ∃ e f o, Flow.UnitMark A e ∧ MotionTest (Flow.Contact A) e f o ∧ op (Flow.Contact A) e f o x y z

def RedrawInverse (A : X → X → X → Prop) (x y : X) :=
  ∃ e f o, Flow.UnitMark A e ∧ MotionTest (Flow.Contact A) e f o ∧ CentreMul (Flow.Contact A) e f o x y e

structure ReadArithmetic (Q : X → X → Prop) (e f o : X) (A : X → X → X → Prop) : Prop where
  edges : Equivalent Q (Flow.Contact A)
  unit : ∀ a, Flow.UnitMark A a ↔ a=e
  returns : MotionTest (Flow.Contact A) e f o
  graph : MotionGraph (Flow.Contact A) e f o A
  standard : MotionArithmetic Q e f o A
  plus : Agree (Redraw A ShiftAdd) (ShiftAdd Q e f o)
  minus : Agree (Redraw A MotionMinus) (MotionMinus Q e f o)
  times : Agree (Redraw A CentreMul) (CentreMul Q e f o)
  powers : Agree (Redraw A MotionPower) (MotionPower Q e f o)
  both : Agree (Redraw A MotionBoth) (MotionBoth Q e f o)
  either : Agree (Redraw A MotionEither) (MotionEither Q e f o)
  inverse : ∀ x y, RedrawInverse A x y ↔ CentreMul Q e f o x y e

theorem redraw_arithmetic (h : MotionTest Q e f o) (v : MotionGraph Q e f o A) :
    ReadArithmetic Q e f o A := by
  have s := motion_test.mp h
  have p := s.1.spine
  have ch := (motion_channel h.marked).mp v
  obtain ⟨g,u⟩ := Polar.identify p s.from_contact ((commute_abelian p).mp s.2.1) ch
  have m := motion_arithmetic p (Flow.arithmetic g u)
  have r := motion_test.mpr (start_equiv s g)
  have k {i j : X} (l : MotionTest (Flow.Contact A) e i j) :
      MotionArithmetic (Flow.Contact A) e i j A :=
    motion_arithmetic l.marked.frame.1 (Flow.arithmetic (fun _ _ => Iff.rfl) u)
  have get (op : (X → X → Prop) → X → X → X → X → X → X → Prop)
      (b : X → X → X → Prop)
      (orig : Agree b (op Q e f o))
      (dec : ∀ i j, MotionArithmetic (Flow.Contact A) e i j A →
        Agree b (op (Flow.Contact A) e i j)) : Agree (Redraw A op) (op Q e f o) := by
    intro x y z
    constructor
    · rintro ⟨a,i,j,ua,t,w⟩
      obtain rfl := (u a).mp ua
      exact (orig _ _ _).mp ((dec i j (k t) _ _ _).mpr w)
    exact fun w => ⟨e,f,o,(u _).mpr rfl,r,(dec _ _ (k r) _ _ _).mp ((orig _ _ _).mpr w)⟩
  refine ⟨g,u,r,?_,m,get _ _ m.plus (fun _ _ l => l.plus),
    get _ _ m.minus (fun _ _ l => l.minus),get _ _ m.times (fun _ _ l => l.times),
    get _ _ m.powers (fun _ _ l => l.powers),get _ _ m.both (fun _ _ l => l.both),
    get _ _ m.either (fun _ _ l => l.either),?_⟩
  · apply (motion_channel r.marked).mpr
    exact ch.imp (fun l x y z => (l x y z).trans (g.quadrance e true x y z))
      (fun l x y z => (l x y z).trans (g.spread e true x y z))
  intro x y
  constructor
  · rintro ⟨a,i,j,ua,t,w⟩
    obtain rfl := (u a).mp ua
    exact (m.inverse _ _).mp (((k t).inverse _ _).mpr w)
  exact fun w => ⟨e,f,o,(u _).mpr rfl,r,((k r).inverse _ _).mp ((m.inverse _ _).mpr w)⟩

def Regenerates (A : X → X → X → Prop) :=
  ∃ e f o, MotionTest (Flow.Contact A) e f o ∧ MotionGraph (Flow.Contact A) e f o A

theorem regenerates : Regenerates A ↔ ∃ Q e f o, MotionTest Q e f o ∧ MotionGraph Q e f o A := by
  refine ⟨fun ⟨_,_,_,v⟩ => ⟨_,_,_,_,v⟩,?_⟩
  rintro ⟨_,_,_,_,h,v⟩
  have r := redraw_arithmetic h v
  exact ⟨_,_,_,r.returns,r.graph⟩

#print axioms Redraw
#print axioms RedrawInverse
#print axioms ReadArithmetic
#print axioms redraw_arithmetic
#print axioms Regenerates
#print axioms regenerates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
