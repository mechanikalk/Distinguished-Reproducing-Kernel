import BJRead
import BJVertical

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

/-- The raw line test forces both laws, even if the slope has
    not been certified rational and the last ordinate is reversed. -/
theorem bj_step (w : rw_marked Q e o f M D P)
    (rn : ZRational Q e o n) (all : BFExact Q e o K L i p n q c W j k a)
    (one : BJPoint Q e o c x U) (two : BJPoint Q e o c y V) (three : BJPoint Q e o c z Z)
    (third : BJThird Q e o n x U y V z) :
    (BJTrace Q e o K L i p z ↔ (BJTrace Q e o K L i p x ↔ BJTrace Q e o K L i p y)) ∧
    (BFEven Q e o n c W z Z ↔ (BFEven Q e o n c W x U ↔ BFEven Q e o n c W y V)) := by
  obtain ⟨m,l,u,xy,lz,mm,test⟩ := third
  rcases test with ⟨ne,d,left,right⟩|⟨same,tan⟩
  · obtain ⟨r,b,rr,rb,first,last,uniq⟩ := bp_slope w rn one.1 one.2.1 two.1 two.2.1 ne
    obtain ⟨v,rv,actual,line⟩ := all.1.2.2.2.1 x U y V r b one.1 one.2.1 one.2.2
      two.1 two.2.1 two.2.2 rr rb first last (.inl ne)
    have eq := (uniq m d left right).1
    obtain ⟨_,_,xy',lv,rr'⟩ := actual.1
    have vz := (an_group w).cancel
      ((ag_rows w ((an_group w).single xy' xy) am_refl am_refl).mp lv) lz
      (am_congr w rr' mm eq eq)
    obtain ⟨Y,rY,_,onV⟩ := actual.2.2.1
    have out : BJPoint Q e o c v Y := ⟨rv,rY,onV⟩
    obtain ⟨tr,even⟩ := (bj_compare all out three).2.mp (.inl vz)
    obtain ⟨s,t⟩ := bj_line all one two out line
    exact ⟨tr.symm.trans s,even.symm.trans t⟩
  have hit : BPFromContact Q e o c z :=
    ⟨x,U,m,l,u,one.1,one.2.1,one.2.2,tan,(ag_rows w am_refl (am_rev same) am_refl).mp xy,lz,mm⟩
  obtain ⟨live,yes⟩ := (bj_bits all three).2.2.mp hit
  obtain ⟨tr,even⟩ := (bj_compare all one two).2.mp (.inl same)
  exact ⟨⟨fun _ => tr,fun _ => live⟩,⟨fun _ => even,fun _ => yes⟩⟩

theorem bj_laws (w : rw_marked Q e o f M D P)
    (rn : ZRational Q e o n) (all : BFExact Q e o K L i p n q c W j k a) :
    BJRule Q e o n c (fun x _ => BJTrace Q e o K L i p x) ∧
    BJRule Q e o n c (BFEven Q e o n c W) := by
  exact ⟨fun _ _ _ _ _ _ one two three third => (bj_step w rn all one two three third).1,
    fun _ _ _ _ _ _ one two three third => (bj_step w rn all one two three third).2⟩

#print axioms bj_step
#print axioms bj_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
