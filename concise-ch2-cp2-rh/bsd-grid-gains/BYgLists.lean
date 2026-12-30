import BYgAdd
import BPoOrder
import BExRoot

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

/-- One strict descent makes room in both differences of families.
    The upper difference uses the same lower list copied by secants.
    No second independent enlargement is assumed. -/
theorem byg_lists (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (old : BUClosed Q e o A B C) (live : BULive Q e o A B y)
    (free : BUFree Q e o A B C y) (yz : BUSpan Q e o A B C y z)
    (nz : ¬ C z) (back : ¬ BUSpan Q e o A B C z y)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l) :
    ∃ F T, BCuList Q e o A B k F ∧ BCuList Q e o A B l T ∧
      (∀ a b, F a b → BUSpan Q e o A B C z a ∧ ¬ C a) ∧
      (∀ a b, T a b → BUSpan Q e o A B C y a ∧ ¬ BUSpan Q e o A B C z a) := by
  have top := bu_span w old live
  have lz := top.1 z yz
  have mid := bu_span w old lz
  obtain ⟨F,first,_,sub⟩ := bpo_order w old lz (bu_replace free yz nz) hk
  have list := bex_list first
  obtain ⟨v,pt⟩ := live
  obtain ⟨T,second,all,_⟩ := bsr_copy w hA hB mask nh mid top list
    (fun a b hit => ⟨(sub a b hit).1,bu_nested yz (sub a b hit).1⟩) pt bu_seed back kl
  refine ⟨F,T,list,second,sub,?_⟩
  intro a b hit
  obtain ⟨ay,_,rev⟩ := all a b hit
  exact ⟨ay,fun za => back (rev _ mid (fun _ h => h) za)⟩

#print axioms byg_lists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
