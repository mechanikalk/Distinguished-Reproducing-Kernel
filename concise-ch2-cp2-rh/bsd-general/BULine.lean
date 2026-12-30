import BUGrid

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

/-- A rational point is tested by the very same difference as the prime grid. -/
def BUPoint (Q : X → X → Prop) (e o A B x y : X) : Prop :=
  ZRational Q e o x ∧ ZRational Q e o y ∧ BUError Q e o A B x y o

/-- Remember both signs together. -/
def BULive (Q : X → X → Prop) (e o A B x : X) : Prop :=
  ∃ y, BUPoint Q e o A B x y

def BUOn (Q : X → X → Prop) (e o A B m b x : X) : Prop :=
  ∃ y r, BUPoint Q e o A B x y ∧ am_mul Q e o m x r ∧ IntrinsicSum Q r b y

/-- One line through all three positions. The sum test keeps multiplicity
    when two agree. If all three agree the closure adds nothing. -/
def BULine (Q : X → X → Prop) (e o A B x y z : X) : Prop :=
  ∃ m b s t, ZRational Q e o m ∧ ZRational Q e o b ∧
    BUOn Q e o A B m b x ∧ BUOn Q e o A B m b y ∧ BUOn Q e o A B m b z ∧
    IntrinsicSum Q x y s ∧ IntrinsicSum Q s z t ∧ am_mul Q e o m m t

theorem bu_live_move (w : rw_marked Q e o f M D P)
    (pt : BULive Q e o A B x) (xu : SameRow Q x u) : BULive Q e o A B u := by
  obtain ⟨y,⟨d,n,hd,nd,hn,dx⟩,hy,r,s,t,v,a,⟨l,xx,xl⟩,Ax,rs,tB,yy,ao⟩ := pt
  exact ⟨y,⟨d,n,hd,nd,hn,am_move w dx am_refl xu am_refl⟩,hy,r,s,t,v,a,
    ⟨l,am_move w xx xu xu am_refl,am_move w xl xu am_refl am_refl⟩,
    am_move w Ax am_refl xu am_refl,rs,tB,yy,ao⟩

/-- Row agreement and the third intersection are the only closure rules. -/
def BUClosed (Q : X → X → Prop) (e o A B : X) (C : X → Prop) : Prop :=
  (∀ x, C x → BULive Q e o A B x) ∧
  (∀ x y, C x → SameRow Q x y → C y) ∧
  ∀ x y z, C x → C y → BULine Q e o A B x y z → C z

theorem bu_live_closed (w : rw_marked Q e o f M D P) :
    BUClosed Q e o A B (BULive Q e o A B) := by
  refine ⟨fun _ pt => pt,fun _ _ => bu_live_move w,?_⟩
  rintro _ _ _ _ _ ⟨_,_,_,_,_,_,_,_,⟨v,_,pt,_⟩,_⟩
  exact ⟨v,pt⟩

#print axioms BUPoint
#print axioms BULive
#print axioms BUOn
#print axioms BULine
#print axioms bu_live_move
#print axioms BUClosed
#print axioms bu_live_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
