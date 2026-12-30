import RHCycleTriangle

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

variable {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : X × X}

/-- On closed words, multiplying a fixed label at every arrival
    gives the same product as multiplying it at every departure. -/
theorem reindex_product (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α F) {W : ι → X → Prop}
    (total : ∀ i, ∃ p, W i p)
    (live : ∀ i p, W i p → Aligned Q e p ∧ ¬ SameRow Q p o)
    (uniq : ∀ i p q, W i p → W i q → SameRow Q p q)
    (h : F (fun i _ => W i) x) : F (fun _ j => W j) x := by
  have weights : ∀ i, ∃ p, W i p ∧ ¬ SameRow Q p o := by
    intro i
    obtain ⟨p,hp⟩ := total i
    exact ⟨p,hp,(live i p hp).2⟩
  obtain ⟨y,g,ry⟩ := word_lift (U:=fun i _ => W i) (V:=fun _ j => W j) w path
    (by
      intro _ j _ _
      obtain ⟨t,ht⟩ := total j
      exact ⟨t,ht,(live j _ ht).1⟩) h
  have eq : x = y := by
    refine pin (rw_exact pin ry) (am_rev (closed_telescope (U:=fun _ j => W j)
      (V:=fun i _ => W i) w path weights ?_ g h))
    intro i j a b ha hb p q hp hq
    obtain ⟨s,pa,_⟩ := am_total w (live i _ hp).1 a
    exact ⟨s,pa,am_move w (aq_comm w pa (live j _ ha).1) (uniq j _ _ ha hq) (uniq i _ _ hp hb) am_refl⟩
  cases eq
  exact g

theorem fan_spokes (w : rw_marked Q e o f M D P)
    (aa : ∃ d, hs_form Q e o sign A₁ A₁ d ∧ ro_positive Q e o d)
    (bb : ∃ d, hs_form Q e o sign A₂ A₂ d ∧ ro_positive Q e o d)
    (live : ¬ hs_form Q e o sign A₁ A₂ o) :
    (∃ x, CycleEdge Q e o sign A₁ A₂ x) ∧ (∃ y, CycleEdge Q e o sign A₂ A₁ y) := by
  obtain ⟨_,ha,pa⟩ := aa
  obtain ⟨_,hb,pb⟩ := bb
  have ra := (hs_args w ha).1
  have rb := (hs_args w hb).1
  have na : ¬ hs_form Q e o sign A₁ A₁ o := fun h => pa.2 (hs_unique w ha h)
  have nb : ¬ hs_form Q e o sign A₂ A₂ o := fun h => pb.2 (hs_unique w hb h)
  exact ⟨(cycle_edge_domain w ra rb).mpr ⟨na,live⟩,
    (cycle_edge_domain w rb ra).mpr ⟨nb,fun h => live (hs_swap w h am_star_zero)⟩⟩

theorem fan_positive (w : rw_marked Q e o f M D P)
    (aa : ∃ d, hs_form Q e o sign A₁ A₁ d ∧ ro_positive Q e o d)
    (bb : ∃ d, hs_form Q e o sign A₂ A₂ d ∧ ro_positive Q e o d)
    (live : ¬ hs_form Q e o sign A₁ A₂ o)
    (h : GramCross Q e o sign A₁ A₂ A₂ A₁ t) : ro_positive Q e o t := by
  obtain ⟨i,hi,pi⟩ := aa
  obtain ⟨j,hj,pj⟩ := bb
  have orig := h
  obtain ⟨a,b,_,_,ab,ba,_,_,_⟩ := orig
  have na : ¬ SameRow Q a o := fun z => live ((hs_zero w ab).mp z)
  have st := hs_adjoint w ab ba
  obtain ⟨m,n,prod,ij,nn,tn⟩ := (gram_at w ab ba hi hj).mp h
  have nm := aq_live w prod na (fun z => na ((aq_star_zero w st).mp z))
  exact ⟨ro_quot w (ro_product w pi.1 pj.1 ij) (rr_norm w st prod) nn tn,
    fun z => nm ((am_zero w tn).mpr (.inl z))⟩

#print axioms reindex_product
#print axioms fan_spokes
#print axioms fan_positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
