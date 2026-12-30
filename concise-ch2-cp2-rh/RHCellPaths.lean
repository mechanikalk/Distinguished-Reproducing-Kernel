import RHCommutePaths
import RHReading

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X Y : Type} {Q M D P : X → X → Prop} {e o f i x : X}
variable {S : X → Prop} {K L : X → X → X → Prop}
variable {R : X → Y → Y → Prop} {init a : Y}

/-- Start at the actual unit mark and update the state with the reading
    of each edge. Neither a prime nor a choice of factorization is supplied. -/
def CellPath (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (R : X → Y → Y → Prop)
    (init : Y) (x : X) (a : Y) : Prop :=
  ∀ A : X → Y → Prop, A e init →
    (∀ x y n a b, A x a → ReadingEdge Q e o S K L x y n → R n a b → A y b) → A x a

theorem cell_path_norm (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (path : CellPath Q e o S K L R init x a) :
    NormPath Q e o i R init x a := by
  refine path (NormPath Q e o i R init) (norm_path_base (unit_one w hi)) ?_
  intro _ _ _ _ _ prev edge step
  obtain ⟨_,hp,pq,pn⟩ := prime_of_edge w pin hi eq k' l' edge
  exact norm_path_step hp prev pq pn step

/-- Moving the starting unit through each prime leaves all readings
    and states unchanged. Only the endpoint representative can change. -/
theorem norm_path_cells (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (path : NormPath Q e o i R init x a) :
    ∃ y, SameImage Q e S y x ∧ CellPath Q e o S K L R init y a := by
  have lift : ∃ y, Associate Q e o i y x ∧ CellPath Q e o S K L R init y a := by
    refine path (fun z v => ∃ y, Associate Q e o i y z ∧ CellPath Q e o S K L R init y v) ?_ ?_
    · exact fun _ hu => ⟨e,(associate_unit w).mpr hu,fun _ start _ => start⟩
    rintro p _ _ n v b hp ⟨y,⟨u,hu,uy⟩,prev⟩ px pn step
    obtain ⟨hy,ny,_⟩ := norm_path_info w hi (cell_path_norm w pin hi eq k' l' prev)
    obtain ⟨z,py,_⟩ := am_total w (gaussian_axis w hp.1) y
    have edge := edge_of_prime w pin hi eq k' l' hp hy ny py pn
    exact ⟨z,⟨u,hu,packet_commute w py uy px⟩,
      fun A start grow => grow y z n v b (prev A start grow) edge step⟩
  obtain ⟨y,yx,cells⟩ := lift
  obtain ⟨hx,nx,_⟩ := norm_path_info w hi path
  exact ⟨y,(same_image_iff w pin hi eq hx nx).mpr yx,cells⟩

#print axioms CellPath
#print axioms cell_path_norm
#print axioms norm_path_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
