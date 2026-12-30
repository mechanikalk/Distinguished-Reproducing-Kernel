import BYxModel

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

/-- Keep the full length and stay inside the original closed family.
    At most one new signed pair is available to the replacement list. -/
def BYySub (Q : X → X → Prop) (e o A B i : X) (C : X → Prop)
    (F : X → X → Prop) (T : X → Prop) (I : X → X → Prop) : Prop :=
  BVPick Q e o A B i T I ∧ (∀ z, T z → C z) ∧
    ∃ x y, ∀ a b, I a b → BVInsert Q F x y a b

/-- If every one-pair replacement misses this signed pair, its
    abscissa lies outside the whole family. First extend each tested
    prefix by the original last pair. Once the prefix is excluded,
    the queried pair itself can take the last place. -/
theorem byy_replace_miss (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (first : BVPick Q e o A B i C F) (pt : BUPoint Q e o A B x y)
    (miss : ∀ T I, BYySub Q e o A B i C F T I → ¬ I x y) : ¬ C x := by
  refine (first (fun j S H => BVPick Q e o A B j S H ∧
    ((∀ T I, BYySub Q e o A B j S H T I → ¬ I x y) → ¬ S x)) ?_ ?_).2 miss
  · intro j jo
    exact ⟨fun _ start _ => start j jo,fun _ bad => bad⟩
  rintro j k S H r s ⟨path,prev⟩ jk point free
  have more : ∀ T I u v, BVPick Q e o A B j T I → BUPoint Q e o A B u v →
      BUFree Q e o A B T u →
      BVPick Q e o A B k (BUSpan Q e o A B T u) (BVInsert Q I u v) :=
    fun T I u v pick pair fresh R start step =>
      step j k T I u v (pick R start step) jk pair fresh
  refine ⟨more S H r s path point free,?_⟩
  intro test hit
  have outside : ¬ S x := by
    apply prev
    rintro T I ⟨pick,sub,u,v,bound⟩ found
    have small := ((byx_restrict w hA hB mask nh
      (bu_closed w (bv_forget w pick).1).2 (bu_closed w (bv_forget w path).1).2
      sub ⟨s,point⟩).mp free).1
    refine test _ _ ⟨more T I r s pick point small,fun _ => byx_incl sub,
      u,v,?_⟩ (.inl found)
    rintro a b (old|last)
    · rcases bound a b old with kept|extra
      · exact .inl (.inl kept)
      exact .inr extra
    exact .inl (.inr last)
  refine test _ _ ⟨more S H x y path pt (bu_replace free hit outside),
    fun _ => bu_nested hit,x,y,?_⟩ (.inr ⟨am_refl,am_refl⟩)
  rintro a b (old|last)
  · exact .inl (.inl old)
  exact .inr last

/-- Disjointness of the two line closures is detected by disjointness
    of signed marks under at most one replacement on each side. -/
theorem byy_apart (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (first : BVPick Q e o A B i C F) (second : BVPick Q e o A B j H' G) :
    (∀ z, H' z → ¬ C z) ↔
      ∀ T U I J, BYySub Q e o A B i C F T I → BYySub Q e o A B j H' G U J →
        ∀ x y, I x y → ¬ J x y := by
  constructor
  · rintro apart T U I J ⟨left,sub,_⟩ ⟨right,incl,_⟩ x y ix jx
    exact apart x (incl x ((bv_forget w right).2.2 x y jx))
      (sub x ((bv_forget w left).2.2 x y ix))
  intro test z hz
  obtain ⟨y,pt⟩ := (bu_closed w (bv_forget w second).1).2.1 z hz
  apply byy_replace_miss w hA hB mask nh first pt
  intro T I left iz
  exact byy_replace_miss w hA hB mask nh second pt
    (fun U J right => test T U I J left right z y iz) hz

#print axioms BYySub
#print axioms byy_replace_miss
#print axioms byy_apart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
