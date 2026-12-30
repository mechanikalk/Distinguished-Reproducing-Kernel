import BZkTail
import BZkChain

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
variable {E₀ : X → Prop}

/-- The observation can be replaced without changing any seed when
    every query and its reverse give the same answer. -/
theorem bzk_transfer {O P' : (X → Prop) → X → Prop}
    (same : ∀ H z, O H z ↔ P' H z) (steps : BZkChain Q e o O k C) :
    BZkChain Q e o P' k C := by
  intro R start step
  refine steps R start ?_
  rintro s t H x prev st ⟨hit,miss,down⟩
  refine step s t H x prev st ⟨(same _ x).mp hit,fun hx => miss ((same H x).mpr hx),?_⟩
  intro y seen fresh
  obtain ⟨z,yz,new,back⟩ := down y ((same _ y).mpr seen)
    (fun hy => fresh ((same H y).mp hy))
  exact ⟨z,(same _ z).mp yz,fun hz => new ((same H z).mpr hz),fun zy => back ((same _ y).mpr zy)⟩

/-- One positive step anywhere in the chain forces the growth test.
    Conversely that single test transfers every step on the same seeds. -/
theorem bzk_chain (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m) (nk : ¬ SameRow Q k o) :
    BZkChain Q e o (BZkTail Q e o A B h i j m G) k C ↔
      BZkChain Q e o (BZkNow Q e o A B h i G) k C ∧ BOFades Q e o (BUCoeff Q e o A B h) j := by
  have law := fun T z => bzk_tail (C:=T) (z:=z) w hA hB mask nh path ij eight
  constructor
  · intro chain
    have fade := chain (fun l _ => ¬ SameRow Q l o → BOFades Q e o (BUCoeff Q e o A B h) j)
      (fun _ lo ne => (ne lo).elim) (fun _ _ _ x _ _ take _ => ((law _ x).mp take.1).2) nk
    exact ⟨bzk_transfer (fun H z =>
      ⟨fun t => ((law H z).mp t).1,fun t => (law H z).mpr ⟨t,fade⟩⟩) chain,fade⟩
  rintro ⟨chain,fade⟩
  exact bzk_transfer (fun H z =>
    ⟨fun t => (law H z).mpr ⟨t,fade⟩,fun t => ((law H z).mp t).1⟩) chain

/-- No point, line closure, trial or freedom hypothesis enters the
    observation tests. The second equivalence keeps both conclusions. -/
theorem bzk_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (eight : BGbEight Q e m) :
    ((∃ C, BZkChain Q e o (BZkNow Q e o A B h i G) k C) ↔ BUIndependent Q e o A B k) ∧
    (¬ SameRow Q k o →
      ((∃ C, BZkChain Q e o (BZkTail Q e o A B h i j m G) k C) ↔
        BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) j)) := by
  have obs := fun T z => bzk_now (C:=T) (z:=z) w mask nh path
  have first : (∃ C, BZkChain Q e o (BZkNow Q e o A B h i G) k C) ↔
      BUIndependent Q e o A B k := by
    constructor
    · rintro ⟨T,steps⟩
      obtain ⟨H,chain,_⟩ := bzk_restore w hA hB obs steps
      exact ⟨H,chain⟩
    rintro ⟨H,chain⟩
    obtain ⟨T,steps,_⟩ := bzk_lift w hA hB obs chain
    exact ⟨T,steps⟩
  refine ⟨first,?_⟩
  intro nk
  have test := fun T => bzk_chain (C:=T) w hA hB mask nh path ij eight nk
  constructor
  · rintro ⟨T,tail⟩
    obtain ⟨steps,fade⟩ := (test T).mp tail
    exact ⟨first.mp ⟨T,steps⟩,fade⟩
  rintro ⟨rank,fade⟩
  obtain ⟨T,steps⟩ := first.mpr rank
  exact ⟨T,(test T).mpr ⟨steps,fade⟩⟩

#print axioms bzk_transfer
#print axioms bzk_chain
#print axioms bzk_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
