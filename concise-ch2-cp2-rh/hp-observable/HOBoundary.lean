import HOCompare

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

variable {φ ψ ρ σ : (X → X → X) → X}
variable {A B C E G J N P' S : X × ((X → X → X) → X)}
variable {U V W Y Z : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))}
variable {l x' y' z' p' q' u' v' a' b' c' d' : X}

theorem ho_vanish (w : rw_marked Q e o f M D P)
    (miss : ∀ t, HTRead Q e o (HOSum Q o) (e,φ) (e,ψ) t → SameRow Q t o) :
    HOSum Q o (fun j => ap_value Q e o (φ j) (ψ j)) o := by
  obtain ⟨m,read⟩ := index_total (u':=fun j => ap_value Q e o (φ j) (ψ j))
    w (ho_idx w) (fun j _ => by
      obtain ⟨v,pair,_⟩ := ap_total w (φ j) (ψ j)
      exact ⟨v,pair⟩)
  exact ht_origin w (ho_idx w) read (miss m (ht_unit_read (φ:=φ) (ψ:=ψ) read w am_one_left))

/-- Compare the two actions and the original graph on exactly the same
    two tested places, graph, and multipliers. -/
theorem ho_boundary (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q) :
    (¬ GraphNull Q e o K L o HOPlaces (HOSum Q o) (HOEdge Q e o K L p)) ∧
      (∃ U V W a b, HTEigen Q e o (HOSum Q o) (HOEdge Q e o K L p) o U V ∧
        HTAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U W ∧
        HTPair Q e o (HOSum Q o) W W a ∧ ¬ SameRow Q a o ∧
        HTPair Q e o (HOSum Q o) V W b ∧ SameRow Q b o) ∧
      ¬ ∃ U V, HOEigen Q e o K L p o U V := by
  have idx := ho_idx w
  refine ⟨ht_edge_nonzero w k' l' idx (.inl (.inr rfl)) ?_,?_,?_⟩
  · intro t ht
    exact ht.imp_left (fun h => h.elim (fun bad => bad.elim) id)
  · refine ht_miss (φ:=fun j => j e o) (ψ:=fun j => j p e) w idx
      ⟨(fun a _ => a),.inl (.inr rfl),am_one_live w⟩
      ⟨(fun _ b => b),.inr rfl,am_one_live w⟩ ?_
    intro φ ρ mem
    obtain ⟨x,inp,rsp⟩ := ho_member w k' l' pr mem
    exact ⟨ho_vanish w (fun _ read => ho_low (x:=e) w inp read),
      ho_vanish w (fun _ read => ho_blind w pr (am_one_right w (am_star_axis w pr)) rsp read)⟩
  intro ev
  exact (ho_positive w pr pn en).2 ((am_zero w ((ho_live w k' l' pr pn en).mp ev)).mpr
    (.inl am_refl))

#print axioms ho_vanish
#print axioms ho_boundary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
