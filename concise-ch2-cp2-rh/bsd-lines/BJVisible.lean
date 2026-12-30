import BJControl
import BJChange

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


variable {g h A B E F G H R S T U V W Y Z : X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- These comparisons quantify over all answers to the line rule.
    The anchor is the only extra reading in the second comparison. -/
def BJAll (Q : X → X → Prop) (e o n c x U y V : X) : Prop :=
  ∀ J, BJRule Q e o n c J → (J x U ↔ J y V)

def BJAtAnchor (Q : X → X → Prop) (e o n c W x U y V : X) : Prop :=
  ∀ J, BJRule Q e o n c J → J W o → (J x U ↔ J y V)

def BJGap (Q : X → X → Prop) (e o : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (s r x : X) : Prop :=
  ∃ t, BJChange Q e o C s r x t ∧ BPSquare Q e o t

/-- A single graph and live shift give one of the two independent
    answers. Together with incidence this captures all line readings. -/
def BJVisible (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n c W a : X) (C : X → X → X → X → X → X → X → X → X → X → Prop) (s r : X) : Prop :=
  (∀ x t, Aligned Q e x → (BJChange Q e o C s r x t ↔ BPTrace Q e o K L i p x t)) ∧
  BJRule Q e o n c (fun x _ => BJGap Q e o C s r x) ∧ ¬ BJGap Q e o C s r W ∧
  ∀ x U y V, BJPoint Q e o c x U → BJPoint Q e o c y V →
    (BJAll Q e o n c x U y V ↔ BSAgree Q e o a x y) ∧
    (BJAll Q e o n c x U y V ↔ BSRelated Q e o n c x U y V) ∧
    (BJAll Q e o n c x U y V ↔ (BJGap Q e o C s r x ↔ BJGap Q e o C s r y) ∧
      (BFEven Q e o n c W x U ↔ BFEven Q e o n c W y V)) ∧
    (BJAtAnchor Q e o n c W x U y V ↔ (BFEven Q e o n c W x U ↔ BFEven Q e o n c W y V))

theorem bj_visible (w : rw_marked Q e o f M D P)
    (rn : ZRational Q e o n) (Wpt : BJPoint Q e o c W o)
    (all : BFExact Q e o K L i p n q c W j k a)
    (trace : BJRule Q e o n c (fun x _ => BJTrace Q e o K L i p x))
    (even : BJRule Q e o n c (BFEven Q e o n c W))
    (control : BJControl Q e o n q c W j)
    (change : ∀ x t, Aligned Q e x → (BJChange Q e o C s r x t ↔ BPTrace Q e o K L i p x t)) :
    BJVisible Q e o K L i p n c W a C s r := by
  have gap : ∀ {x U}, BJPoint Q e o c x U → (BJGap Q e o C s r x ↔ BJTrace Q e o K L i p x) := by
    intro x U pt
    have eq := fun t => change x t (zr_axis w pt.1)
    exact ⟨fun ⟨t,h,sq⟩ => ⟨t,(eq t).mp h,sq⟩,fun ⟨t,h,sq⟩ => ⟨t,(eq t).mpr h,sq⟩⟩
  obtain ⟨_,_,_,_,_,_,wt,ns,jw,_⟩ := all.2.2.1
  have rule : BJRule Q e o n c (fun x _ => BJGap Q e o C s r x) := by
    intro x U y V z Z pt other out line
    exact (gap out).trans ((trace x U y V z Z pt other out line).trans
      ⟨fun h => (gap pt).trans (h.trans (gap other).symm),
       fun h => (gap pt).symm.trans (h.trans (gap other))⟩)
  refine ⟨change,rule,fun h => ns ((bj_trace all Wpt wt).mp ((gap Wpt).mp h)),?_⟩
  intro x U y V pt other
  obtain ⟨sign,bits⟩ := bj_compare all pt other
  have total : BJAll Q e o n c x U y V ↔ BSRelated Q e o n c x U y V :=
    ⟨fun h => bits.mpr ⟨h _ trace,h _ even⟩,fun rel _ law =>
      bj_equal w rn law (control _ law).1 pt other rel⟩
  refine ⟨total.trans sign.symm,total,⟨fun h => ⟨h _ rule,h _ even⟩,
    fun h => total.mpr (bits.mpr ⟨(gap pt).symm.trans (h.1.trans (gap other)),h.2⟩)⟩,
    ⟨fun h => h _ even jw,?_⟩⟩
  intro same J law yes
  have short := (control J law).2.2.2.1 yes
  exact (short x U pt).trans (Iff.trans
    ⟨fun h => h.imp same.mp (fun k => k),fun h => h.imp same.mpr (fun k => k)⟩
    (short y V other).symm)

#print axioms BJAll
#print axioms BJAtAnchor
#print axioms BJGap
#print axioms BJVisible
#print axioms bj_visible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
