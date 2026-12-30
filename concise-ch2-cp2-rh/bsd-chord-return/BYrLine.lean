import BYqModel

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Keep all three signed readings when unpacking an actual line. -/
theorem byr_chord (w : rw_marked Q e o f M D P)
    (line : BULine Q e o A B x y z) :
    ∃ u v t m d, BCuChord Q e o A B x u y v z t m d := by
  obtain ⟨m,d,s,l,rm,rd,⟨u,a,pt,mx,ad⟩,⟨v,b,other,my,bd⟩,
    ⟨t,c,last,mz,cd⟩,xy,sz,mm⟩ := line
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨u,v,t,m,d,pt,other,last,rm,rd,⟨x,a,(zero x).2,mx,ad⟩,
    ⟨y,b,(zero y).2,my,bd⟩,⟨z,c,(zero z).2,mz,cd⟩,s,l,xy,sz,mm⟩

theorem byr_turn (w : rw_marked Q e o f M D P)
    (line : BCuChord Q e o A B x u y v z t m d) :
    BCuChord Q e o A B x u z t y v m d := by
  obtain ⟨pt,other,last,rm,rd,lx,ly,lz,s,n,xy,sz,mm⟩ := line
  obtain ⟨l,xz⟩ := (an_group w).reversible.toProbeSum.total x z
  exact ⟨pt,last,other,rm,rd,lx,lz,ly,l,n,xz,bp_swap w xy sz xz,mm⟩

theorem byr_swap (w : rw_marked Q e o f M D P) (line : BULine Q e o A B x y z) :
    BULine Q e o A B y x z := by
  obtain ⟨m,d,s,n,rm,rd,lx,ly,lz,xy,sz,mm⟩ := line
  exact ⟨m,d,s,n,rm,rd,ly,lx,lz,an_swap w xy,sz,mm⟩

theorem byr_rotate (w : rw_marked Q e o f M D P) (line : BULine Q e o A B x y z) :
    BULine Q e o A B x z y := by
  obtain ⟨_,_,_,_,_,chord⟩ := byr_chord w line
  exact (bcu_lines w (byr_turn w chord)).1

theorem byr_move (w : rw_marked Q e o f M D P) (line : BULine Q e o A B x y z)
    (xx : SameRow Q x i) (yy : SameRow Q y j) (zz : SameRow Q z k) :
    BULine Q e o A B i j k := by
  obtain ⟨_,_,_,m,d,pt,other,last,rm,rd,lx,ly,lz,s,n,xy,sz,mm⟩ := byr_chord w line
  exact ⟨m,d,s,n,rm,rd,
    bcu_on w (bcu_move w pt xx am_refl) (bcu_at_move w lx am_refl am_refl xx am_refl),
    bcu_on w (bcu_move w other yy am_refl) (bcu_at_move w ly am_refl am_refl yy am_refl),
    bcu_on w (bcu_move w last zz am_refl) (bcu_at_move w lz am_refl am_refl zz am_refl),
    (ag_rows w xx yy am_refl).mp xy,(ag_rows w am_refl zz am_refl).mp sz,mm⟩

#print axioms byr_chord
#print axioms byr_turn
#print axioms byr_swap
#print axioms byr_rotate
#print axioms byr_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
