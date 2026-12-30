import HOPlaces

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

/-- Coordinates of the response to the join y, with r the returned scalar. -/
def HORsp (Q : X → X → Prop) (e o r : X) (B : X × ((X → X → X) → X)) (y : X) : Prop :=
  ∃ u v, HOAt Q e o B y v ∧ am_mul Q e o r y u ∧ IntrinsicSum Q u v o

def HORep (Q : X → X → Prop) (e o r : X)
    (U : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))) (x y : X) : Prop :=
  HOAt Q e o U.1 o x ∧ HORsp Q e o r U.2 y

theorem ho_ext (w : rw_marked Q e o f M D P) (first : HOAt Q e o A x y) (second : HOAt Q e o B x y)
    (rc : Aligned Q e C.1) : HTAgree Q e o (HOSum Q o) A C B C := by
  intro a b ac bc
  obtain ⟨u,v,test⟩ := ho_at (A:=C) w rc
  obtain ⟨i,j,low,high,ij⟩ := ho_read w second test bc
  exact ho_eval w first test low high ij ac

theorem ho_same_rsp (w : rw_marked Q e o f M D P) (first : HORsp Q e o r A x)
    (second : HORsp Q e o r B x) (rc : Aligned Q e C.1) :
    HTAgree Q e o (HOSum Q o) A C B C := by
  obtain ⟨u,v,aa,rx,uv⟩ := first
  obtain ⟨i,j,bb,ri,ij⟩ := second
  have vj := an_unique w ((ag_rows w (am_congr w rx ri am_refl am_refl) am_refl am_refl).mp uv) ij
  exact ho_ext w (ho_move w aa am_refl vj) bb rc

theorem ho_member (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (mem : HOEdge Q e o K L p φ ρ) :
    ∃ x, HOAt Q e o (e,φ) o x ∧ HORsp Q e o r (e,ρ) x := by
  obtain ⟨low,join,u,col,neg⟩ := mem
  exact ⟨φ (fun _ b => b),⟨am_move w am_one_left am_refl am_refl low,am_one_left⟩,
    u,ρ (fun _ b => b),⟨am_move w am_one_left am_refl am_refl join,am_one_left⟩,
    (pulls_column_iff w k' l' pr).mp col,neg⟩

theorem ho_realize (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (x : X) :
    ∃ φ ρ, HOEdge Q e o K L p φ ρ ∧ HOAt Q e o (e,φ) o x ∧ HORsp Q e o r (e,ρ) x := by
  obtain ⟨u,rx,_⟩ := am_total w (am_star_axis w (am_star_rev w pr)) x
  obtain ⟨v,uv,_⟩ := (an_group w).inverse u
  exact ⟨fun t => t o x,fun t => t x v,
    ⟨am_refl,am_refl,u,(pulls_column_iff w k' l' pr).mpr rx,uv⟩,⟨am_one_left,am_one_left⟩,
    u,v,⟨am_one_left,am_one_left⟩,rx,uv⟩

theorem ho_present (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (x y : X) : ∃ U, HORep Q e o r U x y := by
  obtain ⟨φ,_,_,left,_⟩ := ho_realize w k' l' pr x
  obtain ⟨_,ρ,_,_,right⟩ := ho_realize w k' l' pr y
  exact ⟨((e,φ),(e,ρ)),left,right⟩

/-- The row (pt,t) reads exactly the discrepancy of an arbitrary pair
    against the returned column. The parameter t ranges over the plane. -/
theorem ho_probe (w : rw_marked Q e o f M D P) (pr : am_star Q e o p r)
    (pt : am_mul Q e o p t u) (pair : HOAt Q e o B x y)
    (rx : am_mul Q e o r x v) (vy : IntrinsicSum Q v y z)
    (read : HTRead Q e o (HOSum Q o) (HORow e u t) B b) :
    ap_value Q e o t z b := by
  obtain ⟨a,c,ux,ty,ac⟩ := ho_read w ho_row pair read
  exact ah_add_right w ((adjoint_pairing w pr pt rx).mp ux) ty vy ac

theorem ho_blind (w : rw_marked Q e o f M D P) (pr : am_star Q e o p r)
    (pt : am_mul Q e o p t u) (rep : HORsp Q e o r B x)
    (read : HTRead Q e o (HOSum Q o) (HORow e u t) B b) : SameRow Q b o := by
  obtain ⟨v,y,pair,rx,vy⟩ := rep
  exact ap_unique w (ho_probe w pr pt pair rx vy read) (weak_zero w t)

theorem ho_low (w : rw_marked Q e o f M D P) (pair : HOAt Q e o B o y)
    (read : HTRead Q e o (HOSum Q o) (HORow e x o) B b) : SameRow Q b o :=
  ho_eval w ho_row pair (weak_zero w x) (ap_zero w y)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1 read

#print axioms HORsp
#print axioms HORep
#print axioms ho_ext
#print axioms ho_same_rsp
#print axioms ho_member
#print axioms ho_realize
#print axioms ho_present
#print axioms ho_probe
#print axioms ho_blind
#print axioms ho_low
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
