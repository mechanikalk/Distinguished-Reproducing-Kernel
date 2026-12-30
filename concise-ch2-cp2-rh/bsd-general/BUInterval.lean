import BUSpan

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

def BUProper (C H : X → Prop) : Prop :=
  (∀ t, C t → H t) ∧ ∃ y, H y ∧ ¬ C y

/-- Compare only the closed families in an interval. Every proper
    enlargement above the lower end still admits an intermediate one. -/
def BUInterval (Q : X → X → Prop) (e o A B : X) (C D : X → Prop) : Prop :=
  BUProper C D ∧ ∀ H, BUClosed Q e o A B H → BUProper C H → (∀ t, H t → D t) →
    ∃ I, BUClosed Q e o A B I ∧ BUProper C I ∧ BUProper I H

/-- The same test can be made point by point or on all closed families.
    In one direction use the smaller span itself. In the other, test
    the interval at the span of the proposed new point. -/
theorem bu_interval (w : rw_marked Q e o f M D P)
    (old : BUClosed Q e o A B C) (pt : BULive Q e o A B x) :
    BUFree Q e o A B C x ↔ BUInterval Q e o A B C (BUSpan Q e o A B C x) := by
  have closed := bu_span w old pt
  constructor
  · intro free
    refine ⟨⟨fun _ => bu_old,x,bu_seed,free.1⟩,?_⟩
    rintro H ok ⟨incl,y,hy,miss⟩ sub
    obtain ⟨z,yz,fresh,no⟩ := free.2 y (sub y hy) miss
    have hz := yz H ok incl hy
    exact ⟨_,bu_span w old (ok.1 z hz),⟨fun _ => bu_old,z,bu_seed,fresh⟩,
      fun _ read => read H ok incl hz,y,hy,no⟩
  rintro ⟨⟨_,a,xa,out⟩,smaller⟩
  refine ⟨fun hit => out (xa C old (fun _ v => v) hit),?_⟩
  intro y xy miss
  have cy := bu_span w old (closed.1 y xy)
  obtain ⟨I,ok,⟨incl,z,hz,fresh⟩,sub,t,yt,no⟩ :=
    smaller _ cy ⟨fun _ => bu_old,y,bu_seed,miss⟩ (fun _ => bu_nested xy)
  exact ⟨z,sub z hz,fresh,fun zy => no (yt I ok incl (zy I ok incl hz))⟩

/-- Count successive strict drops while keeping the same original
    family. Each drop carries a witness to failed recovery. -/
def BUDrops (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (x k y : X) : Prop :=
  ∀ R : X → X → Prop, R o x →
    (∀ i j u v, R i u → IntrinsicSum Q i e j → BUSpan Q e o A B C u v →
      ¬ C v → ¬ BUSpan Q e o A B C v u → R j v) →
    (∀ i j u, R i u → SameRow Q i j → R j u) → R k y

theorem bu_drops (free : BUFree Q e o A B C x) (hk : rc_count Q e o k) :
    ∃ y, BUDrops Q e o A B C x k y ∧ BUSpan Q e o A B C x y ∧ BUFree Q e o A B C y := by
  refine rc_induct hk (fun j => ∃ y, BUDrops Q e o A B C x j y ∧
    BUSpan Q e o A B C x y ∧ BUFree Q e o A B C y) ?_ ?_
  · intro i io
    exact ⟨x,fun _ start _ move => move o i x start (am_rev io),bu_seed,free⟩
  rintro i j _ ⟨y,path,xy,new⟩ ij
  obtain ⟨z,yz,miss,no⟩ := new.2 y bu_seed new.1
  exact ⟨z,fun R start step move => step i j y z (path R start step move) ij yz miss no,
    bu_nested xy yz,bu_replace new yz miss⟩

#print axioms BUProper
#print axioms BUInterval
#print axioms bu_interval
#print axioms BUDrops
#print axioms bu_drops
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
