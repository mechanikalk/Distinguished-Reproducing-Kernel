import BSimReturn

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

/-- A nonempty chain retains its last free step inside the final
    family. Its freedom refers to the preceding closed family. -/
theorem blf_last (w : rw_marked Q e o f M D P)
    (chain : BUChain Q e o A B i C) (ni : ¬ SameRow Q i o) :
    ∃ H u, BUClosed Q e o A B H ∧ BULive Q e o A B u ∧
      BUFree Q e o A B H u ∧ ∀ x, BUSpan Q e o A B H u x → C x := by
  refine (chain (fun j D => BUChain Q e o A B j D ∧
    (¬ SameRow Q j o → ∃ H u, BUClosed Q e o A B H ∧ BULive Q e o A B u ∧
      BUFree Q e o A B H u ∧ ∀ x, BUSpan Q e o A B H u x → D x)) ?_ ?_).2 ni
  · exact fun _ jo => ⟨bu_begin jo,fun nj => (nj jo).elim⟩
  intro j k H u old jk live free
  exact ⟨bu_more old.1 jk live free,fun _ =>
    ⟨H,u,(bu_closed w old.1).2,live,free,fun _ hit => hit⟩⟩

/-- Keep the full selection and its own signed layer. A position
    already inside the selected family supplies the observations
    throughout each sufficiently late finite interval. -/
theorem blf_inside (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (pick : BVPick Q e o A B i C F) (ni : ¬ SameRow Q i o) :
    ∃ a, rc_count Q e o a ∧ ∀ b l t,
      Within Q e o a b → rc_count Q e o l → rc_count Q e o t →
      ∃ s x y z, rc_count Q e o s ∧ C x ∧ BSimRange Q e o A B h F G b l t s x y z := by
  obtain ⟨chain,list,_⟩ := bv_forget w pick
  obtain ⟨H,u,closed,live,free,inside⟩ := blf_last w chain ni
  obtain ⟨a,ha,supply⟩ := bsim_supply w hA hB mask nh path list closed live free
  refine ⟨a,ha,?_⟩
  intro b l t ab hl ht
  obtain ⟨s,x,y,z,hs,ux,_,_,range⟩ := supply b l t ab hl ht
  exact ⟨s,x,y,z,hs,inside x ux,range⟩

#print axioms blf_last
#print axioms blf_inside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
