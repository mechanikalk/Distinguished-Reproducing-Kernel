import BYjRest
import BDsTurn
import BGeRows
import BFsSum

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The complement uses scale one. F records the observed positions.
    R is a trial reading on the quotients, W the resulting row. -/
def BYkSplit (Q : X → X → Prop) (e o : X) (G F R W : X → X → Prop) : Prop :=
  BGeAdd Q e o (BDsPass Q e o G (BYjRest Q e o e F)) (BDsPass Q e o R F) W

/-- The actual split is an equality of entries, before either sum. -/
theorem byk_split (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (coeff : BOData Q e o F) :
    BYkSplit Q e o G F (BODiv Q e o G) (BODiv Q e o G) := by
  have next := bo_repeat_data w data
  have prime := bds_data w next coeff
  have rest := byj_rest w coeff (count_one w)
  have rem := bds_data w data rest
  obtain ⟨V,base,add⟩ := bge_sub w next prime
  have agree : BOAgree Q e o V (BDsPass Q e o G (BYjRest Q e o e F)) := by
    apply (bo_total_iff w base rem).mp
    intro n x y hn nn l r
    obtain ⟨a,na⟩ := (bo_sum_data w (bo_sum_data w next)).1 n hn nn
    obtain ⟨b,nb⟩ := (bo_sum_data w (bo_sum_data w prime)).1 n hn nn
    have xa := (bfs_totals w base prime next add).1 n x b a l nb na
    have ya := byj_transfer w data coeff hn (count_one w)
      (bds_fold w next coeff hn nb) (bds_fold w data rest hn r) na am_one_left
    exact (an_group w).cancel (an_swap w xa) ya am_refl
  intro n x y z hn nn nx ny nz
  obtain ⟨a,na⟩ := base.1 n hn nn
  exact (ag_rows w (agree n a x hn nn na nx) am_refl am_refl).mp (add n a y z hn nn na ny nz)

/-- Once the quotient row agrees, no choice remains in the output. -/
theorem byk_output (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (coeff : BOData Q e o F)
    (alt : BOData Q e o R) (eq : BOAgree Q e o (BODiv Q e o G) R) :
    BYkSplit Q e o G F R (BODiv Q e o G) ∧
    ∀ W, BYkSplit Q e o G F R W → BOAgree Q e o W (BODiv Q e o G) := by
  have next := bo_repeat_data w data
  have orig := byk_split w data coeff
  have same := bds_change w alt coeff eq
  have good : BYkSplit Q e o G F R (BODiv Q e o G) := by
    intro n x y z hn nn nx ny nz
    obtain ⟨a,na⟩ := (bds_data w next coeff).1 n hn nn
    exact (ag_rows w am_refl (same n a y hn nn na ny) am_refl).mp (orig n x a z hn nn nx na nz)
  refine ⟨good,?_⟩
  intro W split n x y hn nn nx ny
  obtain ⟨a,na⟩ := (bds_data w data (byj_rest w coeff (count_one w))).1 n hn nn
  obtain ⟨b,nb⟩ := (bds_data w alt coeff).1 n hn nn
  exact (an_group w).single (split n a b x hn nn na nb nx) (good n a b y hn nn na nb ny)

#print axioms BYkSplit
#print axioms byk_split
#print axioms byk_output
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
