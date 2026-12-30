import BLjFirst
import BLjForward
import BInJump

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

theorem blj_extend (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p)
    (kj : IntrinsicSum Q k e j) (pd : rpow_at Q e o p j d) (dx : G d x)
    (clear : BLjClear Q e o G p k) (hx : rc_count Q e o x) :
    BLjClear Q e o G p j := by
  intro i b y pb ij by'
  rcases hs_row_cases w i j with same|ne
  · exact count_move w hx (data.2.2 d b x y (bmo_count w hp.1 pd)
      (bmo_live w hp.2.1 pd) (rpow_congr w pd pb am_refl (am_rev same)) dx by')
  exact clear i b y pb (bqh_back w kj ij ne) by'

theorem blj_conflict (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (neg : Smaller Q e o x o) : False :=
  read_no_back w neg ⟨x,hx,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1⟩

/-- A negative entry cannot be the unit. Its three original endpoints exist. -/
theorem blj_jump (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (hp : CountPrime Q e o p)
    (pd : rpow_at Q e o p j d) (dx : G d x) (neg : Smaller Q e o x o) :
    BInJump Q e o G d x := by
  apply bin_jump w data (bmo_count w hp.1 pd) (bmo_live w hp.2.1 pd) _ dx
  intro de
  exact blj_conflict w (count_move w (count_one w)
    (data.2.2 e d e x (count_one w) (am_one_live w) (am_rev de) one dx)) neg

/-- If the first location does not have a negative second difference,
    the very next power does. No search at later exponents is needed. -/
theorem blj_two (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (hp : CountPrime Q e o p)
    (kj : IntrinsicSum Q k e j) (jl : IntrinsicSum Q j e l)
    (pd : rpow_at Q e o p j d) (pb : rpow_at Q e o p l b)
    (clear : BLjClear Q e o G p k) (stop : ¬ BLjClear Q e o G p l) :
    (∃ x, G d x ∧ Smaller Q e o x o ∧ BInJump Q e o G d x) ∨
    (BLjClear Q e o G p j ∧ ∃ y, G b y ∧ Smaller Q e o y o ∧ BInJump Q e o G b y) := by
  have hd := bmo_count w hp.1 pd
  have nd := bmo_live w hp.2.1 pd
  obtain ⟨x,dx⟩ := data.1 d hd nd
  rcases bul_sign w (data.2.1 d x hd nd dx) with hx|neg
  · have old := blj_extend w data hp kj pd dx clear hx
    have hb := bmo_count w hp.1 pb
    have nb := bmo_live w hp.2.1 pb
    obtain ⟨y,by'⟩ := data.1 b hb nb
    have bad := (bul_sign w (data.2.1 b y hb nb by')).resolve_left
      (fun hy => stop (blj_extend w data hp jl pb by' old hy))
    exact .inr ⟨old,y,by',bad,blj_jump w data one hp pb by' bad⟩
  exact .inl ⟨x,dx,neg,blj_jump w data one hp pd dx neg⟩

#print axioms blj_extend
#print axioms blj_conflict
#print axioms blj_jump
#print axioms blj_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
