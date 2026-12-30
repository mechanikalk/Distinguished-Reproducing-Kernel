import BEnMatch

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

/-- The exclusion is fixed by the prescribed cube before choosing any
    layer. On the remaining primes the two readings test equality of
    the entire signed tables with any representative of the cube depth. -/
theorem ben_nodes (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e q) (prime : CountPrime Q e o q)
    (corners : BCuCorners Q e o A B j C F R) :
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        (BEnMatch Q e o A B q R (BOTotal Q e o G) p ↔ SameRow Q i j) ∧
        ∀ H, BORepeat Q e o (BUCoeff Q e o A B h) j H →
          (BEnMatch Q e o A B q R (BOTotal Q e o G) p ↔
            BOAgree Q e o (BOTotal Q e o G) (BOTotal Q e o H))) := by
  obtain ⟨b,l,S,list,same,bl,pow⟩ := ben_corners w hA hB mask nh two corners
  have hh := ((bu_mask w hA hB).2 h mask).1
  refine bv_map (bv_join w (bv_keep hh nh) (bcu_loss_count w hA hB list bl)) ?_
  rintro p hp ⟨keep,m,c,r,N,pp,rest,grid,loss⟩
  have left : CountRead Q e o (BVLeft Q e o A B p R) m c r := by
    refine bv_scan rest ?_
    intro t
    constructor
    · rintro ⟨hit,no⟩
      refine ⟨hit,?_⟩
      rintro ⟨x,y,xy,cell⟩
      exact no ⟨x,y,(same x y).mpr xy,cell⟩
    rintro ⟨hit,no⟩
    refine ⟨hit,?_⟩
    rintro ⟨x,y,xy,cell⟩
    exact no ⟨x,y,(same x y).mp xy,cell⟩
  refine ⟨keep,?_⟩
  intro i G path
  have iff' := ben_match w hA hB mask two prime path hp keep pp left grid loss pow
  exact ⟨iff',fun H other => iff'.trans
    (((bu_reading w hA hB mask).2.2.2 i G path).2.2.2 j H other).symm⟩

/-- The candidate cube has no prescribed length. Its own free choices
    and one table on the remaining prime grids recover that length. -/
theorem ben_chain (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e q) (prime : CountPrime Q e o q)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BUChain Q e o A B i C ↔ ∃ j F R, BCuCorners Q e o A B j C F R ∧
      BVOutside Q e o (BEnMatch Q e o A B q R (BOTotal Q e o G)) := by
  constructor
  · intro chain
    obtain ⟨F,pick⟩ := bv_pick chain
    obtain ⟨R,_,_,corners,_⟩ := bcu_count w hA hB mask nh two pick
    exact ⟨i,F,R,corners,bv_map (ben_nodes w hA hB mask nh two prime corners)
      (fun _ _ good => (good.2 i G path).1.mpr am_refl)⟩
  rintro ⟨j,F,R,corners,matchAll⟩
  obtain ⟨t,ht,nt,both⟩ := bv_join w (ben_nodes w hA hB mask nh two prime corners) matchAll
  obtain ⟨p,hp,pt,_⟩ := bce_prime w ht nt (count_one w)
  obtain ⟨good,hit⟩ := both p hp pt
  exact bu_index w (bv_forget w (bcu_pick corners)).1 (am_rev ((good.2 i G path).1.mp hit))

#print axioms ben_nodes
#print axioms ben_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
