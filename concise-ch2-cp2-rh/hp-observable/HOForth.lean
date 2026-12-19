import HOConstruct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

variable {A B C E G J N P' S : X × (α → X)}
variable {U V W Y Z : (X × (α → X)) × (X × (α → X))}

/-- For any relation, each end of a forward pair already passes the
    test of all directions missed by its family. Use a blank opposite
    column in the old reverse comparison. -/
theorem ho_ends (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (go : HTForth Q e o F R A E) :
    HOSeen Q e o F (fun φ => ∃ ρ, R φ ρ) A ∧
    HOSeen Q e o F (fun ρ => ∃ φ, R φ ρ) E := by
  let N : X × (α → X) := (o,A.2)
  have rn : Aligned Q e N.1 := am_null w
  refine ⟨⟨go.1,?_⟩,⟨go.2.1,?_⟩⟩
  · intro C rc miss a ca
    have back : HTBack Q e o F R N C := by
      refine ⟨rn,rc,?_⟩
      intro φ ρ mem u v left right
      exact am_trans (miss φ ⟨ρ,mem⟩ u left) (am_rev (ht_read_zero w right (.inl am_refl)))
    obtain ⟨b,ne⟩ := ht_read_total (A:=N) (B:=E) w idx rn go.2.1
    have eq := ht_flip w idx go.2.1 rn go.1 rc (go.2.2 N C back) a b ca ne
    exact am_trans eq (ht_read_zero w ne (.inl am_refl))
  intro B rb miss a be
  have back : HTBack Q e o F R B N := by
    refine ⟨rb,rn,?_⟩
    intro φ ρ mem u v left right
    exact am_trans (ht_read_zero w left (.inl am_refl)) (am_rev (miss ρ ⟨φ,mem⟩ v right))
  obtain ⟨b,na⟩ := ht_read_total (A:=N) (B:=A) w idx rn go.1
  have eq := ht_flip w idx go.2.1 rb go.1 rn (go.2.2 B N back) b a na be
  exact am_trans (am_rev eq) (ht_read_zero w na (.inl am_refl))

/-- On the repeated edge the old forward comparison supplies both
    families exactly. Its two witnesses may have different joins. -/
theorem ho_forth (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r)
    {Z : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))} :
    HOSpace Q e o (HOSum Q o) (HOEdge Q e o K L p) Z ↔
    (∃ E, HTForth Q e o (HOSum Q o) (HOEdge Q e o K L p) Z.1 E) ∧
    (∃ A, HTForth Q e o (HOSum Q o) (HOEdge Q e o K L p) A Z.2) := by
  constructor
  · intro space
    obtain ⟨x,y,left,right⟩ := (ho_space w k' l' pr).mp space
    obtain ⟨_,ρ,_,_,out⟩ := ho_realize w k' l' pr x
    obtain ⟨φ,_,_,inp,_⟩ := ho_realize w k' l' pr y
    exact ⟨⟨(e,ρ),ho_forward w k' l' pr left out⟩,⟨(e,φ),ho_forward w k' l' pr inp right⟩⟩
  rintro ⟨⟨_,one⟩,⟨_,two⟩⟩
  exact ⟨(ho_ends w (ho_idx w) one).1,(ho_ends w (ho_idx w) two).2⟩

#print axioms ho_ends
#print axioms ho_forth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
