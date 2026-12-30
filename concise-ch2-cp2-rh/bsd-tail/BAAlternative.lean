import BEReturn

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

/-- A nonempty independent selection always admits a fresh mark inside
    its own closed family. The last generator is already enough. -/
theorem ba_inside (w : rw_marked Q e o f M D P)
    (pick : BVPick Q e o A B j C F) (nj : ¬ SameRow Q j o) :
    ∃ z v, BUPoint Q e o A B z v ∧ BVFresh Q F z ∧ C z := by
  refine (pick (fun i H G => BVPick Q e o A B i H G ∧
    (¬ SameRow Q i o → ∃ z v, BUPoint Q e o A B z v ∧ BVFresh Q G z ∧ H z))
    ?_ ?_).2 nj
  · exact fun _ io => ⟨fun _ start _ => start _ io,fun no => (no io).elim⟩
  rintro i k H G x y ⟨prev,_⟩ ik point free
  have picked : BVPick Q e o A B k (BUSpan Q e o A B H x) (BVInsert Q G x y) :=
    fun R start more => more i k H G x y (prev R start more) ik point free
  refine ⟨picked,?_⟩
  intro _
  obtain ⟨chain,_,incl⟩ := bv_forget w prev
  have closed := (bu_closed w chain).2
  obtain ⟨z,xz,hz,no⟩ := free.2 x bu_seed free.1
  have live := (bu_span w closed ⟨y,point⟩).1 z xz
  obtain ⟨v,pt⟩ := id live
  refine ⟨z,v,pt,?_,xz⟩
  rintro a b (old|⟨ax,_⟩) za
  · exact hz (closed.2.1 a z (incl a b old) (am_rev za))
  exact no ((bu_span w closed live).2.1 z x bu_seed (am_trans za ax))

/-- Keep the same initial choices. The first list adds a free point.
    The second adds a different point already forced by those choices. -/
theorem ba_alternative (w : rw_marked Q e o f M D P)
    (pick : BVPick Q e o A B j C F) (nj : ¬ SameRow Q j o) (jk : IntrinsicSum Q j e k)
    (pt : BUPoint Q e o A B x y) (free : BUFree Q e o A B C x) :
    BVPick Q e o A B k (BUSpan Q e o A B C x) (BVInsert Q F x y) ∧
    ∃ z v, BUPoint Q e o A B z v ∧ BVFresh Q F z ∧ C z ∧ ¬ SameRow Q x z ∧
      ¬ BUFree Q e o A B C z ∧ BVList Q e o A B k (BVInsert Q F z v) := by
  obtain ⟨z,v,hit,new,cz⟩ := ba_inside w pick nj
  obtain ⟨chain,list,_⟩ := bv_forget w pick
  exact ⟨fun R start more => more j k C F x y (pick R start more) jk pt free,
    z,v,hit,new,cz,fun xz => free.1 ((bu_closed w chain).2.2.1 z x cz (am_rev xz)),
    fun independent => independent.1 cz,bv_insert list jk hit new⟩

#print axioms ba_inside
#print axioms ba_alternative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
