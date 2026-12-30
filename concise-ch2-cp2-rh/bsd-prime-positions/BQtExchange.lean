import BJtReturn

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


/-- A cell left by the old cube excludes every old representative
    of the signed pair occupying it. -/
theorem bqt_unmarked (w : rw_marked Q e o f M D P)
    (unmarked : ¬ BVMarked Q e o p R t) (cell : BVCell Q e o p a b t) :
    ¬ ∃ u v, R u v ∧ SameRow Q a u ∧ SameRow Q b v := by
  rintro ⟨u,v,hit,au,bv⟩
  exact unmarked ⟨u,v,hit,bv_cell_move w cell au bv am_refl⟩

/-- Every new corner of this very doubling can serve as the last
    generator over the same old family. It recovers the entire span. -/
theorem bqt_exchange (w : rw_marked Q e o f M D P)
    (closed : BUClosed Q e o A B C) (pt : BUPoint Q e o A B x y)
    (free : BUFree Q e o A B C x) (cr : BCuCorners Q e o A B i C F R)
    (rule : BCuDouble Q e o A B x z y R S) (hit : S a b)
    (away : ¬ ∃ u v, R u v ∧ SameRow Q a u ∧ SameRow Q b v) :
    BUPoint Q e o A B a b ∧ BUFree Q e o A B C a ∧ ¬ C a ∧
      ∀ t, BUSpan Q e o A B C a t ↔ BUSpan Q e o A B C x t := by
  have source : ∃ u v, SameRow Q a u ∧ SameRow Q b v ∧ BUPoint Q e o A B u v ∧
      BUFree Q e o A B C u ∧ ∀ t, BUSpan Q e o A B C x t ↔ BUSpan Q e o A B C u t := by
    rcases (rule a b).mp hit with (old|⟨ax,by'⟩)|⟨r,s,u,v,_,_,rs,chord,au,bv⟩
    · exact (away ⟨a,b,old,am_refl,am_refl⟩).elim
    · exact ⟨x,y,ax,by',pt,free,fun _ => ⟨fun h => h,fun h => h⟩⟩
    exact ⟨u,v,au,bv,chord.2.2.1,bcu_exchange w closed free ((bcu_inside w cr).2 r s rs) chord⟩
  obtain ⟨u,v,au,bv,point,other,same⟩ := source
  have miss : ¬ C a := fun ca => other.1 (closed.2.1 a u ca au)
  have ua : BUSpan Q e o A B C u a := fun _ hc _ hu => hc.2.1 u a hu (am_rev au)
  have back : BUSpan Q e o A B C a u := fun _ hc _ ha => hc.2.1 a u ha au
  exact ⟨bcu_move w point (am_rev au) (am_rev bv),bu_replace other ua miss,miss,
    fun t => ⟨fun atA => (same t).mpr (bu_nested ua atA),
      fun atX => bu_nested back ((same t).mp atX)⟩⟩

#print axioms bqt_unmarked
#print axioms bqt_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
