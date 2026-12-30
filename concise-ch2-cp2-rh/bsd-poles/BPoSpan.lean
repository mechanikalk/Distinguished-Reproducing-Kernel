import BPoOrder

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

/-- If the third position lies in C, the same chord recovers either
    of its inputs from the other over C. -/
theorem bpo_back (w : rw_marked Q e o f M D P)
    (line : BULine Q e o A B x y z) (cz : C z) :
    BUSpan Q e o A B C x y ∧ BUSpan Q e o A B C y x := by
  obtain ⟨m,b,s,t,rm,rb,first,second,last,xy,sz,mm⟩ := line
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,xz⟩ := plus x z
  obtain ⟨d,yz⟩ := plus y z
  have ay := an_swap w (az_rotate w (an_swap w xy) xz sz)
  have dx := an_swap w (az_rotate w xy yz sz)
  exact ⟨fun H closed incl hx => closed.2.2 x z y hx (incl z cz)
    ⟨m,b,a,t,rm,rb,first,last,second,xz,ay,mm⟩,
    fun H closed incl hy => closed.2.2 y z x hy (incl z cz)
      ⟨m,b,d,t,rm,rb,second,last,first,yz,dx,mm⟩⟩

/-- Inside any free adjoining, one can insist on a pole outside the
    preceding family, even if that family already contains poles. -/
theorem bpo_span (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (old : BUClosed Q e o A B C)
    (pt : BULive Q e o A B x) (free : BUFree Q e o A B C x) :
    ∃ z, BPoFamily Q e o A B n n z ∧ BUSpan Q e o A B C x z ∧ BUFree Q e o A B C z := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨r,hr,hn⟩ := cd_mul w hh prime.1
  obtain ⟨s,rs⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨F,list,order,inside⟩ := bpo_order w old pt free (rc_succ hr rs)
  have closed := bu_span w old pt
  rcases bpo_extract w two prime hA hB mask nh hn rs list with
    ⟨a,b,ab,hit⟩|⟨a,b,u,v,z,ab,uv,ne,line,hit⟩
  · obtain ⟨xa,no⟩ := inside a b ab
    exact ⟨a,⟨closed.1 a xa,hit⟩,xa,bu_replace free xa no⟩
  have xz := closed.2.2 a u z (inside a b ab).1 (inside u v uv).1 line
  exact ⟨z,⟨closed.1 z xz,hit⟩,xz,bu_replace free xz
    (fun cz => order a b u v ab uv ne (bpo_back w line cz))⟩

#print axioms bpo_back
#print axioms bpo_span
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
