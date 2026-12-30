import BYrShift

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

theorem byr_exchange (w : rw_marked Q e o f M D P)
    (line : BCuChord Q e o A B x u y v z t m d) :
    BCuChord Q e o A B y v x u z t m d := by
  obtain ⟨pt,other,last,rm,rd,lx,ly,lz,s,n,xy,sz,mm⟩ := line
  exact ⟨other,pt,last,rm,rd,ly,lx,lz,s,n,an_swap w xy,sz,mm⟩

theorem byr_contact (w : rw_marked Q e o f M D P) (pt : BUPoint Q e o A B r ρ)
    (hit : BULine Q e o A B r r i) :
    ∃ j a c, BCuChord Q e o A B r ρ r ρ i j a c := by
  obtain ⟨_,j,a,c,_,_,last,ra,rc,lx,_,lz,rest⟩ := byr_first w pt hit
  exact ⟨j,a,c,pt,pt,last,ra,rc,lx,lx,lz,rest⟩

/-- The all-equal rule can add nothing. All other returns at r have
    the same output, independently of the sign chosen there. -/
theorem byr_unique (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (pt : BUPoint Q e o A B r ρ) (first : BULine Q e o A B r r i)
    (second : BULine Q e o A B r r k) (ni : ¬ SameRow Q r i) (nk : ¬ SameRow Q r k) :
    SameRow Q i k := by
  obtain ⟨_,_,_,left⟩ := byr_contact w pt first
  obtain ⟨_,_,_,right⟩ := byr_contact w pt second
  have eq := bcu_tangent w hA hB mask nh (byr_turn w left) (byr_turn w right)
    ni nk am_refl am_refl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rr,si,aa⟩ := left
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rr',sk,bb⟩ := right
  have grp := an_group w
  exact grp.cancel ((ag_rows w (grp.single rr rr') am_refl am_refl).mp si)
    sk (am_congr w aa bb eq eq)

/-- Either alternative would make one return to the preceding family
    sufficient for every sign of every new chord. -/
def BYrBack (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (r : X) : Prop :=
  BUPoint Q e o A B r o ∨ ∃ i, C i ∧ BULine Q e o A B r r i

theorem byr_both (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C) (miss : ¬ C r)
    (back : BYrBack Q e o A B C r) (nz : ¬ SameRow Q r z)
    (cx : C x) (one : BULine Q e o A B r z x) (two : BULine Q e o A B r z k) :
    C k := by
  obtain ⟨σ,t,l,b,q,right⟩ := byr_chord w two
  obtain ⟨ρ,u,m,d,old⟩ := byr_first w right.2.1 (byr_swap w one)
  have same : SameRow Q ρ σ → C k := fun eq => closed.2.1 x k cx
    (bcu_third w old (byr_exchange w right) (fun zr => nz (am_rev zr)) am_refl eq).1
  rcases bdr_sign w old.2.1 right.1 with eq|opp
  · exact same eq
  rcases back with root|⟨i,ci,hit⟩
  · exact same (am_trans (broot_blank w root old.2.1) (am_rev (broot_blank w root right.1)))
  obtain ⟨_,_,_,left⟩ := byr_contact w old.2.1 hit
  have line := byr_exchange w (byr_turn w (byr_exchange w old))
  exact closed.2.2 x i k cx ci (byr_shift w hA hB line left right opp nz
    (.inl nz) (.inr (.inl (fun ri => miss (closed.2.1 i r ci (am_rev ri))))))

#print axioms byr_exchange
#print axioms byr_contact
#print axioms byr_unique
#print axioms BYrBack
#print axioms byr_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
