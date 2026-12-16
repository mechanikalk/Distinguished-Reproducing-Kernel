import GlueStep

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionGlue
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance SectionLimit CycleForms PhaseGrowth
variable {X Y Z U V W : Pt F} {M N : Pt F → Pt F → Prop}

theorem even_transfer (step : ∀ X U, M X U → Update compactPoint negPoint po M X U)
    (ab : a*b= -𝟙) (hd : det X Y ≠ 𝟘) :
    M X (sm a X) ↔ M Y (sm a Y) := by
  obtain ⟨Z,xz,yz⟩ := common hd
  have left := (zero_cell _ _).mpr xz
  have right := (zero_cell _ _).mpr yz
  have ba := (mulC b a).trans ab
  exact ⟨fun x => force_next step (force_next step x left ab) (edge_swap right) ba,
    fun y => force_next step (force_next step y right ab) (edge_swap left) ba⟩

theorem transfer_mark (step : ∀ X U, M X U → Update compactPoint negPoint po M X U)
    (ab : a*b= -𝟙) (nx : X ≠ po) :
    M pe (sm a pe) ↔ M X (sm a X) := by
  rcases Fld.dec (det pe X) 𝟘 with z|nz
  · have ef : det (pe : Pt F) pf ≠ 𝟘 := by
      rw [show det (pe : Pt F) pf=𝟙 by fring [det,pe,pf]]
      exact Fld.one_ne_zero
    have fy : det pf X ≠ 𝟘 := by
      intro e
      rw [show det pe X=X.2 by fring [det,pe]] at z
      rw [show det pf X= -X.1 by fring [det,pf]] at e
      exact nx (pair_eq (neg_inj (e.trans neg_zero.symm)) z)
    exact (even_transfer step ab ef).trans (even_transfer step ab fy)
  exact even_transfer step ab nz

/-- A single retained cell supplies both partners over every live
    input. No global assignment of images is chosen. -/
theorem orbit_pair (step : ∀ X U, M X U → Update compactPoint negPoint po M X U) (cell : M X U) :
    ∃ a b : F, a≠𝟘 ∧ b≠𝟘 ∧ a† = -a ∧ b† = -b ∧ a*b = -𝟙 ∧ U=sm a X ∧
      ∀ Y, Y ≠ po → M Y (sm a Y) ∧ M Y (sm b Y) := by
  obtain ⟨nx,a,na,sa,rfl⟩ := candidate_read.mp (step _ _ cell).1
  obtain ⟨b,nb,sb,ab⟩ := skew_partner na sa
  have mark := (transfer_mark step ab nx).mpr cell
  have all (Y) (ny : Y ≠ po) := (transfer_mark step ab ny).mp mark
  refine ⟨a,b,na,nb,sa,sb,ab,rfl,?_⟩
  intro Y ny
  obtain ⟨W,yw⟩ := nbr ny
  have wy := edge_swap ((zero_cell _ _).mpr yw)
  exact ⟨all Y ny,force_next step (all W (edge_live wy)) wy ab⟩

/-- The two branches by themselves are an exact fixed relation. -/
theorem pair_fixed (na : a≠𝟘) (nb : b≠𝟘) (sa : a† = -a) (sb : b† = -b) (ab : a*b= -𝟙) :
    let R := fun X U : Pt F => X≠po ∧ (U=sm a X ∨ U=sm b X)
    ∀ X U, R X U ↔ Update compactPoint negPoint po R X U := by
  intro R
  apply fixed_from_forward
  rintro X U ⟨nx,h⟩
  rcases h with rfl|rfl
  · refine ⟨candidate_read.mpr ⟨nx,a,na,sa,rfl⟩,?_⟩
    intro Y xy
    exact ⟨_,⟨edge_live (edge_swap xy),.inr rfl⟩,((paired_tables sb ab X Y).1.trans xy)⟩
  refine ⟨candidate_read.mpr ⟨nx,b,nb,sb,rfl⟩,?_⟩
  intro Y xy
  exact ⟨_,⟨edge_live (edge_swap xy),.inl rfl⟩,
    (paired_tables sa ((mulC _ _).trans ab) X Y).1.trans xy⟩

#print axioms even_transfer
#print axioms transfer_mark
#print axioms orbit_pair
#print axioms pair_fixed
end Concise.FieldModel.SectionGlue
