import RHBasisEval

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c a' b' c' d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- Appending zero coefficients beyond a band's degree changes
    neither the value nor its name. Neither enumeration needs to
    be in order, and x may be zero. -/
theorem basis_pad (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (nm : Within Q e o n m)
    (small : BandSegment Q e o n a I H) (big : BandSegment Q e o m b J G)
    (rx : Aligned Q e x) (ev : BasisEval Q e o H (BasisEntry Q e o n) x y) :
    BasisEval Q e o G (BasisEntry Q e o n) x y := by
  let T (i z : X) := ∃ a p, BasisEntry Q e o n i a ∧ rpow_at Q e o x i p ∧ am_mul Q e o a p z
  let U := fun i j z => (i = j ∧ T i z) ∨ (i ≠ j ∧ z = o)
  have include' (i : X) (hi : I i) : J i := by
    obtain ⟨ci,h⟩ := (small.2.1 i).mp hi
    exact (big.2.1 i).mpr ⟨ci,within_trans w h nm⟩
  have rows : H (fun i => G (U i)) y :=
    index_map (u':=T) small.1 ev (fun i _ hi t => basis_sum_spike w big.1 (include' i hi) t)
  have cols := index_exchange_forward (U:=U) w pin small.1 big.1 rows
  refine basis_sum_map (B:=T) w big.1 cols ?_
  intro j z hj col
  have cj := ((big.2.1 j).mp hj).1
  obtain ⟨a,l,label,path⟩ := basis_entry_total w pin hn cj
  rcases ro_cases w a with ao|na
  · have outside := (zcoeff_cut w pin hn label path).mp ao
    have zero : H (fun _ r => r = o) z := by
      refine index_map small.1 col ?_
      intro i r hi cell
      have ne : i ≠ j := fun h => outside ((small.2.1 j).mp (h ▸ hi)).2
      exact (cell.resolve_left (fun h => ne h.1)).2
    have zo := index_single (u':=fun _ r => r = o) w small.1 (fun _ _ _ _ r t => by
      cases r
      cases t
      exact am_refl) zero (index_zero w small.1)
    obtain ⟨p,_,power,_⟩ := rpow_total w rx cj
    exact ⟨o,⟨a,p,⟨l,label,path⟩,power,am_move w am_zero_left (am_rev ao) am_refl am_refl⟩,zo⟩
  exact basis_sum_extract (A:=T) w small.1
    ((small.2.1 j).mpr ⟨cj,(zcoeff_support w pin hn label path).mp na⟩) col

#print axioms basis_pad
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
