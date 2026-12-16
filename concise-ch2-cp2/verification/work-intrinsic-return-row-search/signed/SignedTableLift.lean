import SignedProbe
import SignedPhases
import SignedSurface

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

/-- Extend an action on the plane by a specified action on the
    leading row. The two uses are row agreement and adjoint. -/
def hs_extend (Q : X → X → Prop) (e : X) (J R : X → X → Prop) (A U : X × X) :=
  Aligned Q e A.1 ∧ J A.1 U.1 ∧ R A.2 U.2

theorem hs_extend_total (all : ∀ x, ∃ u, R x u)
    (scalar : ∀ a, Aligned Q e a → ∃ b, J a b) : hs_defined Q e (hs_extend Q e J R) := by
  intro A ra
  obtain ⟨b,ab⟩ := scalar A.1 ra
  obtain ⟨u,xu⟩ := all A.2
  exact ⟨(b,u),ra,ab,xu⟩

theorem hs_match_tables
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (h : hs_match K L x y u v) : hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v := by
  obtain ⟨⟨r,xy,uv⟩,s,yx,vu⟩ := h
  exact ⟨⟨r,(first x y r).mp xy,(first u v r).mp uv⟩,
    s,(second x y s).mp yx,(second u v s).mp vu⟩

theorem hs_match_of_cells (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (h : ∀ r, K x y r → K u v r) (g : ∀ s, L x y s → L u v s) : hs_match K L x y u v := by
  obtain ⟨⟨r,kr,_⟩,s,ls,_⟩ := ac_total w x y
  have xy := (first x y r).mpr kr
  have yx := (second x y s).mpr ls
  exact ⟨⟨r,xy,h r xy⟩,s,yx,g s yx⟩

/-- A common output per face is sufficient, even if no representative
    of an output has been selected in advance. -/
theorem hs_table_pair (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u)
    (hits : ∀ {x y u v}, R x u → R y v → hs_match K L x y u v)
    (xu : R x u) (yv : R y v) : ap_value Q e o x y a ↔ ap_value Q e o u v a :=
  hs_whole_pair w all (by
    intro x y u v h g
    exact hs_match_tables first second (hits h g)) xu yv

theorem hs_extend_pair (w : rw_marked Q e o f M D P)
    (keep : ∀ {x y u v}, R x u → R y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o u v a)
    (sign : Bool) : hs_preserves Q e o sign (hs_extend Q e (SameRow Q) R) := by
  rintro A B U V ⟨_,au,xu⟩ ⟨_,bv,yv⟩ r
  constructor
  · rintro ⟨i,j,k,t,bi,ai,xy,kt,jt⟩
    exact ⟨i,j,k,t,am_star_move w bi bv am_refl,am_move w ai au am_refl am_refl,
      (keep xu yv k).mp xy,kt,jt⟩
  rintro ⟨i,j,k,t,bi,ai,uv,kt,jt⟩
  exact ⟨i,j,k,t,am_star_move w bi (am_rev bv) am_refl,am_move w ai (am_rev au) am_refl am_refl,
    (keep xu yv k).mpr uv,kt,jt⟩

/-- The two cubed tables test the full homogeneous forms, provided
    every plane input participates. Neither sign is supplied as a law. -/
theorem hs_table_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u) :
    (∀ {x y u v}, R x u → R y v → hs_match K L x y u v) ↔
      ∀ sign, hs_preserves Q e o sign (hs_extend Q e (SameRow Q) R) := by
  constructor
  · intro hits
    apply hs_extend_pair w
    intro x y u v xu yv a
    exact hs_table_pair w first second all hits xu yv
  intro law x y u v xu yv
  have au : hs_extend Q e (SameRow Q) R (e,x) (e,u) := ⟨am_unit,am_refl,xu⟩
  have bv : hs_extend Q e (SameRow Q) R (e,y) (e,v) := ⟨am_unit,am_refl,yv⟩
  obtain ⟨_,h,g⟩ := hp_ordered_cells w first second law au bv
  exact hs_match_of_cells w first second (fun r => (h r).mp) (fun s => (g s).mp)

#print axioms hs_extend
#print axioms hs_extend_total
#print axioms hs_match_tables
#print axioms hs_match_of_cells
#print axioms hs_table_pair
#print axioms hs_extend_pair
#print axioms hs_table_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
