import BSrCount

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

/-- Measure both losses on the same prime grid, against the same count. -/
def BSrGrid (Q : X → X → Prop) (e o A B : X) (T U : X → X → Prop) (x y : X) : Prop :=
  BVOutside Q e o fun p => ∃ N a b r s, BUCount Q e o A B p N ∧
    BARead Q e o A B p T a r ∧ BARead Q e o A B p U b s ∧
    IntrinsicSum Q a x N ∧ IntrinsicSum Q b y N

theorem bsr_grid (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (big : BCuList Q e o A B s T) (small : BCuList Q e o A B r U)
    (sx : IntrinsicSum Q s e x) (ry : IntrinsicSum Q r e y) :
    BSrGrid Q e o A B T U x y := by
  refine bv_map (bv_join w (bcu_loss_count w hA hB big sx) (bcu_loss_count w hA hB small ry)) ?_
  rintro p hp ⟨⟨l,a,c,N,pl,first,one,ax⟩,q,b,d,J,pq,last,two,by'⟩
  obtain ⟨_,_,_,unique⟩ := bu_count w hA hB hp
  have same := am_trans (am_rev (unique p J am_refl two)) (unique p N am_refl one)
  exact ⟨N,a,b,c,d,one,⟨l,pl,first⟩,⟨q,pq,last⟩,ax,(ag_rows w am_refl am_refl same).mp by'⟩

/-- Even if the two presentations exclude different finite sets,
    a common prime identifies both counts. -/
theorem bsr_read (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (ht : rc_count Q e o t) (hm : rc_count Q e o m)
    (walk : BSrWalk Q e o A B t m i C s r T U) (grid : BSrGrid Q e o A B T U x y) :
    BUChain Q e o A B i C ∧ rpow_at Q e o t i x ∧ rpow_at Q e o m i y := by
  obtain ⟨chain,big,small,_,_,powers⟩ := bsr_count w hA hB ht hm walk
  obtain ⟨v,sv⟩ := (an_group w).reversible.toProbeSum.total s e
  obtain ⟨u,ru⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨p,_,hp,_,⟨N,a,b,_,_,one,left,right,av,bu⟩,J,c,d,_,_,two,first,last,cx,dy⟩ :=
    bv_witness w (bv_join w (bsr_grid w hA hB big small sv ru) grid)
  obtain ⟨_,_,_,unique⟩ := bu_count w hA hB hp
  have same := am_trans (am_rev (unique p N am_refl one)) (unique p J am_refl two)
  have vx := (an_group w).cancel
    ((ag_rows w (ba_single w left first).1 am_refl am_refl).mp av) cx same
  have uy := (an_group w).cancel
    ((ag_rows w (ba_single w right last).1 am_refl am_refl).mp bu) dy same
  exact ⟨chain,powers x y ((ag_rows w am_refl am_refl vx).mp sv)
    ((ag_rows w am_refl am_refl uy).mp ru)⟩

#print axioms BSrGrid
#print axioms bsr_grid
#print axioms bsr_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
