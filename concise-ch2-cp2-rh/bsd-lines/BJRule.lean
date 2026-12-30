import BSRelation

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

def BJPoint (Q : X → X → Prop) (e o c x U : X) : Prop :=
  ZRational Q e o x ∧ ZRational Q e o U ∧ FibrePoint Q e o c x U

/-- Is z the remaining abscissa of a measured chord or tangent?
    Do not choose an ordinate above z, or assume a rational slope. -/
def BJThird (Q : X → X → Prop) (e o n x U y V z : X) : Prop :=
  ∃ m l u, IntrinsicSum Q x y l ∧ IntrinsicSum Q l z u ∧ am_mul Q e o m m u ∧
    ((¬ SameRow Q x y ∧ ∃ d, BPLineAt Q e o n m d x U ∧ BPLineAt Q e o n m d y V) ∨
      (SameRow Q x y ∧ BPContact Q e o m x U))

/-- On any point over the remaining abscissa the answer says whether
    the first two answers agree. No independent vertical rule. -/
def BJRule (Q : X → X → Prop) (e o n c : X) (J : X → X → Prop) : Prop :=
  ∀ x U y V z Z, BJPoint Q e o c x U → BJPoint Q e o c y V → BJPoint Q e o c z Z →
    BJThird Q e o n x U y V z → (J z Z ↔ (J x U ↔ J y V))

theorem bj_neutral (law : BJRule Q e o n c J) (pt : BJPoint Q e o c z Z)
    (hit : BPFromContact Q e o c z) : J z Z := by
  obtain ⟨x,U,m,l,u,rx,rU,onX,tan,xx,lz,mm⟩ := hit
  have first : BJPoint Q e o c x U := ⟨rx,rU,onX⟩
  exact (law x U x U z Z first first pt ⟨m,l,u,xx,lz,mm,.inr ⟨am_refl,tan⟩⟩).mpr
    ⟨fun h => h,fun h => h⟩

def BJVertical (Q : X → X → Prop) (e o c : X) (J : X → X → Prop) : Prop :=
  ∀ x U y V, BJPoint Q e o c x U → BJPoint Q e o c y V →
    SameRow Q x y → (J x U ↔ J y V)

/-- All consistent readings factor through the incidence comparison.
    No hypothesis about a signed state is needed here. -/
theorem bj_equal (w : rw_marked Q e o f M D P)
    (rn : ZRational Q e o n) (law : BJRule Q e o n c J) (vertical : BJVertical Q e o c J)
    (first : BJPoint Q e o c x U) (last : BJPoint Q e o c y V)
    (rel : BSRelated Q e o n c x U y V) : J x U ↔ J y V := by
  rcases hs_row_cases w x y with same|ne
  · exact vertical x U y V first last same
  obtain ⟨m,d,z,left,right,third,hit⟩ := rel.resolve_left ne
  obtain ⟨l,u,xy,lz,mm⟩ := third.1
  obtain ⟨Z,rZ,_,pt⟩ := third.2.2.1
  obtain ⟨r,_,rr,_,_,_,uniq⟩ := bp_slope w rn first.1 first.2.1 last.1 last.2.1 ne
  have eq := (uniq m d left right).1
  have ru := zr_mul w rr rr (am_move w mm (am_rev eq) (am_rev eq) am_refl)
  have out : BJPoint Q e o c z Z := ⟨zr_sub w ru (zr_add w first.1 last.1 xy) lz,rZ,pt⟩
  exact (law x U y V z Z first last out ⟨m,l,u,xy,lz,mm,.inl ⟨ne,d,left,right⟩⟩).mp
    (bj_neutral law out hit)

#print axioms BJPoint
#print axioms BJThird
#print axioms BJRule
#print axioms bj_neutral
#print axioms BJVertical
#print axioms bj_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
