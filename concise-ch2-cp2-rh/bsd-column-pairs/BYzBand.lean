import BYzEqual
import BYzFirst
import BYzMoment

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

/-- The diagonal supplies one compulsory member of every fiber.
    Every other member uses up one of the two remaining places. -/
theorem byz_extra (w : rw_marked Q e o f M D P)
    (_two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e t)
    (ed : IntrinsicSum Q e d s) (st : Within Q e o s t) : Within Q e o d u := by
  obtain ⟨z,hz,sz⟩ := st
  obtain ⟨y,dy⟩ := (an_group w).reversible.toProbeSum.total d z
  have yu := (an_group w).cancel (az_rotate w ed dy sz) (an_swap w three) am_refl
  exact ⟨z,hz,(ag_rows w am_refl am_refl yu).mp dy⟩

/-- Start the scan with the actual allowance for the zero column.
    After that column each step adds at most two off-diagonal pairs. -/
theorem byz_band (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e t)
    (first : ∀ x s d, SameRow Q x o → BYzSum Q e o p (BYzEqual Q e o A p x) s →
      IntrinsicSum Q e d s → Within Q e o d u → Within Q e o d r)
    (read : BYzSum Q e o p (fun x s => BYzSum Q e o p (BYzEqual Q e o A p x) s) b)
    (le : IntrinsicSum Q l e p) (ul : am_mul Q e o u l m)
    (rm : IntrinsicSum Q r m v) :
    ∃ d, rc_count Q e o d ∧ IntrinsicSum Q p d b ∧ Within Q e o d v := by
  have hu := rc_succ (count_one w) two
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  have scan : (SameRow Q p o ∧ SameRow Q b o) ∨
      ∃ n d i j, rc_count Q e o n ∧ IntrinsicSum Q n e p ∧ rc_count Q e o d ∧
        IntrinsicSum Q p d b ∧ am_mul Q e o u n i ∧ IntrinsicSum Q r i j ∧ Within Q e o d j := by
    refine read (fun k b => Within Q e o k p → (SameRow Q k o ∧ SameRow Q b o) ∨
      ∃ n d i j, rc_count Q e o n ∧ IntrinsicSum Q n e k ∧ rc_count Q e o d ∧
        IntrinsicSum Q k d b ∧ am_mul Q e o u n i ∧ IntrinsicSum Q r i j ∧ Within Q e o d j)
      (fun _ _ ko bo _ => .inl ⟨ko,bo⟩) ?_ (bo_inside w)
    intro i j a b hi prev ij step jp
    obtain ⟨_,s,⟨x,xj,row⟩,as'⟩ :=
      step.resolve_right (fun no => no.1 (cd_zero w (rc_succ hi ij) am_refl))
    have ix := rc_injective w ij xj am_refl
    have xp := bh_up w ⟨e,count_one w,am_one_live w,xj⟩ jp
    obtain ⟨_,⟨d,hd,ed⟩,st⟩ := byz_fiber w hp hA (count_move w hi ix) xp two three row
    have du := byz_extra w two three ed st
    apply Or.inr
    rcases prev (within_trans w ⟨e,count_one w,ij⟩ jp) with ⟨io,ao⟩|⟨n,c,y,z,_,ni,hc,ic,un,ry,cz⟩
    · have ej := (rc_add_zero w io).mp (an_swap w ij)
      have sb := (rc_add_zero w ao).mp (an_swap w as')
      exact ⟨o,d,o,r,rc_null am_refl,(ag_rows w io am_refl am_refl).mp ij,hd,
        (ag_rows w ej am_refl sb).mp ed,am_zero_right w (cd_axis w hu),
        (rc_add_zero w am_refl).mpr am_refl,first x s d (am_trans (am_rev ix) io) row ed du⟩
    obtain ⟨g,cd⟩ := add c d
    obtain ⟨k,_,ui⟩ := cd_mul w hu hi
    obtain ⟨h,rk⟩ := add r k
    have yu := ag_distrib w ni un (am_one_right w (cd_axis w hu)) ui
    exact ⟨i,g,k,h,hi,ij,count_add w hc hd cd,bp_grid w ic ed as' ij cd,ui,rk,
      bds_harmonic_add w cz du cd (defect_assoc w ry yu rk)⟩
  obtain ⟨n,d,i,j,_,ne,hd,pd,un,ri,z,hz,dz⟩ := scan.resolve_left (fun a => hp.2.1 a.1)
  have im := am_congr w un ul am_refl (rc_injective w ne le am_refl)
  have jv := grp.single ((ag_rows w am_refl im am_refl).mp ri) rm
  exact ⟨d,hd,pd,z,hz,(ag_rows w am_refl am_refl jv).mp dz⟩

#print axioms byz_extra
#print axioms byz_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
