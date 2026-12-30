import BInControl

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

/-- The position given by contact on the prime cube supplies all
    the finite comparisons inside its own span. -/
def BInSeed (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X) : Prop :=
  ∃ n p c j z t y h, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧
    IntrinsicSum Q e i p ∧ PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧
    hs_cube Q e o n c ∧ BSDCubic Q e o K L i p n c ∧
    am_mul Q e o n n j ∧ IntrinsicSum Q z n t ∧ am_mul Q e o j t e ∧
    BUPoint Q e o o c z y ∧ BPoAt Q e o n n z ∧
    BUFree Q e o o c (fun _ => False) z ∧ BUIndependent Q e o o c e ∧
    BUMask Q e o o c h ∧ ¬ SameRow Q h o ∧
    ∀ l, rc_count Q e o l → BInControl Q e o n o c h n l (fun _ => False) z

theorem bin_seed (w : rw_marked Q e o f M D P)
    (src : BPoEight Q e o K L i) : BInSeed Q e o K L i := by
  obtain ⟨n,p,c,j,z,t,y,h,two,prime,ei,hp,pn,cube,curve,nn,zn,jt,pt,pole,
    free,first,mask,nh,_,_⟩ := src
  have empty : BUClosed Q e o o c (fun _ => False) :=
    ⟨fun _ h => h.elim,fun _ _ h _ => h,fun _ _ _ h _ _ => h⟩
  have hc := bp_whole_cube w (.inl prime.1) cube
  have zero : Whole Q e o o := .inl (rc_null am_refl)
  have reach : BInReach Q e o o c n n := ⟨fun _ hit => hit,fun _ _ => bpo_span w two prime zero hc mask nh⟩
  exact ⟨n,p,c,j,z,t,y,h,two,prime,ei,hp,pn,cube,curve,nn,zn,jt,pt,pole,free,first,mask,nh,
    fun _ => bin_control w two prime zero hc mask nh (.inl prime.1)
      ⟨e,.inl (count_one w),am_one_right w (cd_axis w prime.1)⟩ reach empty
      ⟨⟨y,pt⟩,pole⟩ free⟩

#print axioms BInSeed
#print axioms bin_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
