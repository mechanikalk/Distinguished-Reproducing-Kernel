import BYbReturn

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

/-- All cleared scans below a fixed endpoint use its one clearing. -/
theorem byc_read (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (hl : rc_count Q e o l) (cov : BACovers Q e o n l) :
    ∃ x, BOScan Q e o (BSpSlice Q e o G l) o n x := by
  obtain ⟨a,total⟩ := bcn_average_read w data hn cov
  obtain ⟨v,nv⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨_,x,_,_,_,read,_⟩ := bcn_mean_first w data hl total nv
  exact ⟨x,read⟩

theorem byc_part (read : BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o n a) :
    BOScan Q e o (BNpPart Q e o (BSmSize Q e o G) l) o n a := by
  refine bsx_scan (F := BSpSlice Q e o (BSmSize Q e o G) l) ?_ read
  rintro i x ⟨j,y,hj,ij,entry,jy⟩
  exact .inr ⟨j,y,hj,ij,entry,.inl ⟨entry.1,jy⟩⟩

theorem byc_pos (w : rw_marked Q e o f M D P)
    (read : BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o n a) :
    rc_count Q e o a :=
  (biv_seen w (byc_part read) (fun _ _ _ _ _ => bnp_count w)).1

theorem byc_mono (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hl : rc_count Q e o l) (hi : rc_count Q e o i) (hn : rc_count Q e o n)
    (le : Within Q e o i n)
    (left : BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o i x)
    (right : BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o n y) :
    Within Q e o x y :=
  (bsz_flat_mono w (bnp_part w (bmag_size_data w data) hl)
    (fun _ _ _ _ => bnp_count w) hi hn le (byc_part left) (byc_part right)).2

#print axioms byc_read
#print axioms byc_part
#print axioms byc_pos
#print axioms byc_mono
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
