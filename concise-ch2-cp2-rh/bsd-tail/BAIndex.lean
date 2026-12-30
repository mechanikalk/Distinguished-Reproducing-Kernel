import BACharge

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- A change of representative of the final index keeps the value. -/
theorem ba_rename (w : rw_marked Q e o f M D P)
    (scan : BOScan Q e o (BACharge Q e o (BUCoeff Q e o A B h) l) o i v)
    (ib : SameRow Q i b) :
    BOScan Q e o (BACharge Q e o (BUCoeff Q e o A B h) l) o b v := by
  rcases bo_cases scan with ⟨io,vo⟩|⟨a,s,ha,read,ai,step⟩
  · exact bo_start (am_trans (am_rev ib) io) vo
  obtain ⟨_,u,⟨hu,x,ix,sign⟩,su⟩ := step.resolve_right
    (fun no => no.1 (cd_zero w (rc_succ ha ai) am_refl))
  have ab := (ag_rows w am_refl am_refl ib).mp ai
  refine bo_next ha read ab (.inl ⟨cd_zero w (rc_succ ha ab) am_refl,
    u,⟨hu,x,bu_move w ix ib am_refl,?_⟩,su⟩)
  rcases sign with pos|⟨y,z,lx,iu,yz⟩
  · exact .inl pos
  exact .inr ⟨y,z,lx,am_move w iu ib am_refl am_refl,yz⟩

theorem ba_prefix (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (bn : Within Q e o b n)
    (scan : BOScan Q e o (BACharge Q e o (BUCoeff Q e o A B h) l) o n s) :
    ∃ u, BOScan Q e o (BACharge Q e o (BUCoeff Q e o A B h) l) o b u ∧
      Within Q e o u s := by
  let R := BACharge Q e o (BUCoeff Q e o A B h) l
  refine (scan (fun d v => BOScan Q e o R o d v ∧
    (Within Q e o b d → ∃ u, BOScan Q e o R o b u ∧ Within Q e o u v)) ?_ ?_).2 bn
  · intro d v dz vz
    refine ⟨bo_start dz vz,?_⟩
    rintro ⟨a,ha,ba⟩
    have bz := (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w ha)
      ((ag_rows w am_refl am_refl dz).mp ba)).1
    exact ⟨v,bo_start bz vz,bo_inside w⟩
  intro a d u v ha ih ad step
  have now := bo_next ha ih.1 ad step
  refine ⟨now,?_⟩
  intro bd
  rcases hs_row_cases w b d with eq|ne
  · exact ⟨v,ba_rename w now (am_rev eq),bo_inside w⟩
  obtain ⟨x,read,xu⟩ := ih.2 (bqh_back w ad bd ne)
  obtain ⟨_,y,hit,uy⟩ := step.resolve_right (fun no => no.1 (cd_zero w (rc_succ ha ad) am_refl))
  exact ⟨x,read,within_trans w xu ⟨y,hit.1,uy⟩⟩

#print axioms ba_rename
#print axioms ba_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
