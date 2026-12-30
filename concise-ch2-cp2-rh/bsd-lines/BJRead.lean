import BJCycle
import BFReturn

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


variable {g h A B C D' E F G H R S T U V W Y Z : X}
variable {J : X → X → Prop}

/-- A measurement on the abscissa alone. -/
def BJTrace (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i p x : X) : Prop :=
  ∃ T, BPTrace Q e o K L i p x T ∧ BPSquare Q e o T

theorem bj_trace (all : BFExact Q e o K L i p n q c W j k a)
    (pt : BJPoint Q e o c x U) (tr : BPTrace Q e o K L i p x T) :
    BJTrace Q e o K L i p x ↔ BPSquare Q e o T := by
  refine ⟨?_,fun sq => ⟨T,tr,sq⟩⟩
  rintro ⟨R,rd,sq⟩
  have test := (all.2.2.2.2 x U x U R T pt.1 pt.2.1 pt.2.2 pt.1 pt.2.1 pt.2.2 rd tr).2
  exact (test.mp (.inl am_refl)).1.mp sq

theorem bj_bits (all : BFExact Q e o K L i p n q c W j k a)
    (pt : BJPoint Q e o c x U) :
    (BJTrace Q e o K L i p x ∨ ¬ BJTrace Q e o K L i p x) ∧
    (BFEven Q e o n c W x U ∨ ¬ BFEven Q e o n c W x U) ∧
    (BPFromContact Q e o c x ↔ BJTrace Q e o K L i p x ∧ BFEven Q e o n c W x U) := by
  obtain ⟨⟨T,tr⟩,tests⟩ := all.2.2.2.1 x U pt.1 pt.2.1 pt.2.2
  obtain ⟨cover,tab⟩ := tests T tr
  have sq := bj_trace all pt tr
  refine ⟨?_,?_,tab.1.trans ⟨fun h => ⟨sq.mpr h.1,h.2⟩,fun h => ⟨sq.mp h.1,h.2⟩⟩⟩
  · rcases cover with ⟨yes,_⟩|⟨no,_⟩
    · exact .inl (sq.mpr yes)
    exact .inr (fun hit => no (sq.mp hit))
  rcases cover with ⟨_,hit|xn⟩|⟨_,xw|xe⟩
  · exact .inl (.inl hit)
  · exact .inr (tab.2.1.mp xn).2
  · exact .inl (tab.2.2.1.mp xw).2
  exact .inr (tab.2.2.2.mp xe).2

theorem bj_compare (all : BFExact Q e o K L i p n q c W j k a)
    (pt : BJPoint Q e o c x U) (other : BJPoint Q e o c y V) :
    (BSAgree Q e o a x y ↔ BSRelated Q e o n c x U y V) ∧
    (BSRelated Q e o n c x U y V ↔ (BJTrace Q e o K L i p x ↔ BJTrace Q e o K L i p y) ∧
      (BFEven Q e o n c W x U ↔ BFEven Q e o n c W y V)) := by
  obtain ⟨T,tr⟩ := (all.2.2.2.1 x U pt.1 pt.2.1 pt.2.2).1
  obtain ⟨R,rt⟩ := (all.2.2.2.1 y V other.1 other.2.1 other.2.2).1
  obtain ⟨eq,both⟩ := all.2.2.2.2 x U y V T R pt.1 pt.2.1 pt.2.2 other.1 other.2.1 other.2.2 tr rt
  have left := bj_trace all pt tr
  have right := bj_trace all other rt
  exact ⟨eq,both.trans ⟨fun h => ⟨left.trans (h.1.trans right.symm),h.2⟩,
    fun h => ⟨left.symm.trans (h.1.trans right),h.2⟩⟩⟩

theorem bj_line (all : BFExact Q e o K L i p n q c W j k a)
    (one : BJPoint Q e o c x U) (two : BJPoint Q e o c y V) (three : BJPoint Q e o c z Z)
    (line : BSLine Q e o a q c m d x y z) :
    (BJTrace Q e o K L i p z ↔ (BJTrace Q e o K L i p x ↔ BJTrace Q e o K L i p y)) ∧
    (BFEven Q e o n c W z Z ↔ (BFEven Q e o n c W x U ↔ BFEven Q e o n c W y V)) := by
  obtain ⟨sx,ex,tx⟩ := bj_bits all one
  obtain ⟨sy,ey,ty⟩ := bj_bits all two
  obtain ⟨sz,ez,tz⟩ := bj_bits all three
  obtain ⟨a1,a2⟩ := bj_compare all one two
  obtain ⟨b1,b2⟩ := bj_compare all one three
  obtain ⟨c1,c2⟩ := bj_compare all two three
  obtain ⟨_,xy,xz,yz⟩ := line
  have cycle : BJCycle (BJTrace Q e o K L i p x) (BJTrace Q e o K L i p y)
      (BJTrace Q e o K L i p z) (BFEven Q e o n c W x U) (BFEven Q e o n c W y V)
      (BFEven Q e o n c W z Z) :=
    ⟨(a1.trans a2).symm.trans (xy.trans tz),(b1.trans b2).symm.trans (xz.trans ty),
     (c1.trans c2).symm.trans (yz.trans tx)⟩
  exact ⟨bj_cycle cycle sx sz ex ey ez,bj_cycle (bj_other cycle) ex ez sx sy sz⟩

#print axioms BJTrace
#print axioms bj_trace
#print axioms bj_bits
#print axioms bj_compare
#print axioms bj_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
