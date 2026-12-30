import BEnProper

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

/-- All marks lie in C. A single position of C missing from their
    closure rules out every construction of these marks as C's corners.
    Nevertheless every table gives the same test on both lists. -/
def BEnCompare (Q : X → X → Prop) (e o A B q j : X) (C : X → Prop) (R : X → X → Prop) : Prop :=
  ∃ H U x b, BUChain Q e o A B j H ∧ BUClosed Q e o A B H ∧ (∀ u, H u → C u) ∧ C x ∧ ¬ H x ∧
    BCuList Q e o A B b U ∧ (∀ a c, U a c → H a) ∧
    (∀ k V, ¬ BCuCorners Q e o A B k C V U) ∧
    BVOutside Q e o (fun p =>
      (∀ t, BVMarked Q e o p R t → ¬ BVMarked Q e o p U t) ∧
      (∀ N, BVTally Q e o A B p R N ↔ BVTally Q e o A B p U N) ∧
      ∀ T, BEnMatch Q e o A B q R T p ↔ BEnMatch Q e o A B q U T p)

theorem ben_compare (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e q) (prime : CountPrime Q e o q)
    (corners : BCuCorners Q e o A B j C F R) (nj : ¬ SameRow Q j o) :
    BEnCompare Q e o A B q j C R := by
  obtain ⟨b,_,S,list,same,_⟩ := ben_corners w hA hB mask nh two corners
  obtain ⟨_,_,_,_,reach⟩ := bin_reach w two prime hA hB mask nh (rpow_one w (cd_axis w prime.1))
  have chain := (bv_forget w (bcu_pick corners)).1
  obtain ⟨H,U,x,shorter,closed,sub,cx,miss,marks,inside,away⟩ := ben_lower w reach chain nj list
  refine ⟨H,U,x,b,shorter,closed,sub,cx,miss,marks,inside,ben_exclude w closed cx miss inside,?_⟩
  refine bv_map (bv_join w (bsg_separate w list marks away) (bsg_equal w hA hB list marks)) ?_
  rintro p _ ⟨distinct,counts,_⟩
  have cells : ∀ t, BVMarked Q e o p R t ↔ BVMarked Q e o p S t := by
    intro t
    constructor
    · rintro ⟨a,c,ac,cell⟩
      exact ⟨a,c,(same a c).mpr ac,cell⟩
    rintro ⟨a,c,ac,cell⟩
    exact ⟨a,c,(same a c).mp ac,cell⟩
  have rest : ∀ t, BVLeft Q e o A B p R t ↔ BVLeft Q e o A B p S t :=
    fun t => ⟨fun h => ⟨h.1,fun hit => h.2 ((cells t).mpr hit)⟩,
      fun h => ⟨h.1,fun hit => h.2 ((cells t).mp hit)⟩⟩
  have equal : ∀ N, BVTally Q e o A B p R N ↔ BVTally Q e o A B p U N := by
    intro N
    refine Iff.trans ?_ (counts N)
    constructor
    · rintro ⟨m,a,s,sq,read,ae⟩
      exact ⟨m,a,s,sq,bv_scan read rest,ae⟩
    rintro ⟨m,a,s,sq,read,ae⟩
    exact ⟨m,a,s,sq,bv_scan read (fun t => (rest t).symm),ae⟩
  exact ⟨fun t hit => distinct t ((cells t).mp hit),equal,
    fun _ => ⟨ben_transfer w (fun N => (equal N).mp),ben_transfer w (fun N => (equal N).mpr)⟩⟩

#print axioms BEnCompare
#print axioms ben_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
