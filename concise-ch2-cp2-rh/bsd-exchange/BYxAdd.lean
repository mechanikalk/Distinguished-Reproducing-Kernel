import BYxFree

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

/-- Two disjoint closed families obtained by independent insertions
    admit a common chain of the sum length. At each prefix of the second
    chain, intersecting the new span with its final family recovers
    precisely that prefix. Thus the next insertion stays free. -/
theorem byx_add (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (first : BUChain Q e o A B i C) (second : BUChain Q e o A B j H')
    (apart : ∀ x, H' x → ¬ C x) (sum : IntrinsicSum Q i j k) :
    ∃ T, BUChain Q e o A B k T ∧ (∀ t, C t → T t) ∧ (∀ t, H' t → T t) ∧
      ∀ U, BUClosed Q e o A B U → (∀ t, C t → U t) → (∀ t, H' t → U t) →
        ∀ t, T t → U t := by
  have full := (bu_closed w second).2
  have result := second (fun b I => BUClosed Q e o A B I ∧
    ((∀ t, I t → H' t) → ∀ l, IntrinsicSum Q i b l →
      ∃ T, BUChain Q e o A B l T ∧ (∀ t, C t → T t) ∧
        (∀ t, I t ↔ T t ∧ H' t) ∧
        ∀ U, BUClosed Q e o A B U → (∀ t, C t → U t) → (∀ t, I t → U t) →
          ∀ t, T t → U t)) (by
      intro b bo
      refine ⟨byx_null,?_⟩
      intro _ l ib
      exact ⟨C,bu_index w first ((rc_add_zero w bo).mp ib),fun _ ct => ct,
        fun t => ⟨fun bad => bad.elim,fun both => apart t both.2 both.1⟩,
        fun _ _ incl _ => incl⟩) (by
      rintro b a I r ⟨closed,prev⟩ ba live free
      refine ⟨bu_span w closed live,?_⟩
      intro incl l ia
      obtain ⟨d,ib⟩ := (an_group w).reversible.toProbeSum.total i b
      obtain ⟨T,path,left,meet,least⟩ := prev (fun t it => incl t (bu_old it)) d ib
      have span := (bu_closed w path).2
      have hr := incl r bu_seed
      obtain ⟨one,miss⟩ := (byx_free w hA hB mask nh closed live).mp free
      have next : BUFree Q e o A B T r := by
        refine (byx_free w hA hB mask nh span live).mpr ⟨one,?_⟩
        intro t rt tt
        exact miss t rt ((meet t).mpr ⟨tt,rt H' full (fun _ h => h.elim) hr⟩)
      refine ⟨_,bu_more path (defect_assoc w ib ba ia) live next,
        fun t ct => bu_old (left t ct),
        fun _ => byx_intersect w hA hB span full closed meet hr,?_⟩
      intro U family old joined t hit
      exact hit U family (least U family old (fun u iu => joined u (bu_old iu)))
        (joined r bu_seed))
  obtain ⟨T,path,left,meet,least⟩ := result.2 (fun _ hit => hit) k sum
  exact ⟨T,path,left,fun t ht => ((meet t).mp ht).1,least⟩

#print axioms byx_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
