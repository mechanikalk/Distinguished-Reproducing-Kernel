import BLoStep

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


/-- The original induction with a line record at each adjoining.
    The prime is the same for every step, including earlier steps. -/
def BLoChain (Q : X → X → Prop) (e o A B h p k : X) (C : X → Prop) : Prop :=
  ∀ R : X → (X → Prop) → Prop,
    (∀ i, SameRow Q i o → R i (fun _ => False)) →
    (∀ i j H x, R i H → IntrinsicSum Q i e j → BULive Q e o A B x →
      BUFree Q e o A B H x →
      (∃ y z r a b, (H y ∨ SameRow Q x y) ∧ ¬ SameRow Q x z ∧
        BLoAt Q e o A B h r p a b x y z) → R j (BUSpan Q e o A B H x)) → R k C

theorem blo_common (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (chain : BUChain Q e o A B k C) :
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧ BLoChain Q e o A B h p k C) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  refine (chain (fun k H => BUChain Q e o A B k H ∧
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧ BLoChain Q e o A B h p k H)) ?_ ?_).2
  · intro i io
    exact ⟨bu_begin io,bv_map (bv_keep hh nh)
      (fun _ _ keep => ⟨keep,fun _ start _ => start i io⟩)⟩
  rintro i j H x ⟨prior,old⟩ ij pt free
  obtain ⟨y,z,r,s,a,b,cy,ne,hr,ar,br,hs,room,ab,triple⟩ :=
    blo_step w hA hB (bu_closed w prior).2 pt free
  refine ⟨bu_more prior ij pt free,bv_map (bv_join w old
    (bv_join w (bce_wide w hr) (bce_wide w hs))) ?_⟩
  rintro p hp ⟨⟨keep,prev⟩,wide,ws⟩
  have atP := blo_at w hr ar br hp wide mask hs room ws ab triple
  exact ⟨keep,fun R start step =>
    step i j H x (prev R start step) ij pt free ⟨y,z,r,a,b,cy,ne,atP⟩⟩

/-- The same terminal family is kept across primes. -/
theorem blo_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    BUIndependent Q e o A B k ↔
    ∃ C, BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧ BLoChain Q e o A B h p k C) := by
  constructor
  · rintro ⟨H,chain⟩
    exact ⟨H,blo_common w hA hB mask nh chain⟩
  rintro ⟨H,out⟩
  obtain ⟨_,_,_,_,_,chain⟩ := bv_witness w out
  exact ⟨H,fun R start step =>
    chain R start (fun i j T x prev ij pt free _ => step i j T x prev ij pt free)⟩

#print axioms BLoChain
#print axioms blo_common
#print axioms blo_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
