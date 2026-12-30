import BYwTail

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

/-- Excluding the primes of t preserves the actual product law. -/
theorem byw_factors (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fac : BBFactors Q e o G) (t : X) :
    BBFactors Q e o (BSpRough Q e o t G) := by
  intro p k d m n x y z hp pow hm miss dm dx my nz
  have hd := bmo_count w hp.1 pow
  have keep : BSpAvoid Q e o t n ↔ BSpAvoid Q e o t d ∧ BSpAvoid Q e o t m := by
    constructor
    · intro good
      exact ⟨fun q hq qd => good q hq (cd_trans w qd ⟨m,hm,dm⟩),
        fun q hq qm => good q hq (cd_trans w qm ⟨d,hd,aq_comm w dm (cd_axis w hm)⟩)⟩
    rintro ⟨left,right⟩ q hq qn
    exact (count_euclid w hq hd hm dm qn).elim (left q hq) (right q hq)
  rcases nz with ⟨gone,zo⟩|⟨ok,read⟩
  · rcases dx with ⟨_,xo⟩|⟨clean,ix⟩
    · exact am_move w am_zero_left (am_rev xo) am_refl (am_rev zo)
    have yo := (my.resolve_right (fun hit => gone (keep.mpr ⟨clean,hit.1⟩))).2
    have ax := am_star_axis w (whole_real w (data.2.1 d x hd (bmo_live w hp.2.1 pow) ix))
    exact am_move w (am_zero_right w ax) am_refl (am_rev yo) (am_rev zo)
  exact fac p k d m n x y z hp pow hm miss dm
    (dx.resolve_left (fun bad => bad.1 (keep.mp ok).1)).2
    (my.resolve_left (fun bad => bad.1 (keep.mp ok).2)).2 read

theorem byw_filters (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (ht : rc_count Q e o t) (hd : rc_count Q e o d)
    (td : am_mul Q e o t d u) :
    BOAgree Q e o (BSpRough Q e o u G) (BSpRough Q e o d (BSpRough Q e o t G)) := by
  intro n a b hn nn first last
  have keep : BSpAvoid Q e o u n ↔ BSpAvoid Q e o t n ∧ BSpAvoid Q e o d n := by
    constructor
    · intro good
      exact ⟨fun p hp pn pt => good p hp pn (cd_trans w pt ⟨d,hd,td⟩),
        fun p hp pn pd => good p hp pn (cd_trans w pd ⟨t,ht,aq_comm w td (cd_axis w hd)⟩)⟩
    rintro ⟨left,right⟩ p hp pn pu
    exact (count_euclid w hp ht hd td pu).elim (left p hp pn) (right p hp pn)
  rcases first with ⟨bad,ao⟩|⟨ok,na⟩
  · rcases last with ⟨_,bo⟩|⟨nd,⟨_,bo⟩|⟨nt,_⟩⟩
    · exact am_trans ao (am_rev bo)
    · exact am_trans ao (am_rev bo)
    exact (bad (keep.mpr ⟨nt,nd⟩)).elim
  have nb := (last.resolve_left (fun miss => miss.1 (keep.mp ok).2)).2
  exact data.2.2 n n a b hn nn am_refl na
    (nb.resolve_left (fun miss => miss.1 (keep.mp ok).1)).2

theorem byw_agree (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (out : BOData Q e o H) (same : BOAgree Q e o G H)
    (tail : BYqTail Q e o G) : BYqTail Q e o H := by
  obtain ⟨c,hc,nc,d,k,g,cc,hd,nd,hk,nk,hg,ng,early,late⟩ := tail
  have left := bmag_size_data w data
  have right := bmag_size_data w out
  have eq := bcl_magnitudes w data same
  have pos : ∀ n b, rc_count Q e o n → rc_count Q e o b → ¬ SameRow Q b o →
      Within Q e o b n → ¬ SameRow Q n o := by
    rintro n b _ hb nb ⟨i,hi,bi⟩ no
    exact nb (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hi)
      ((ag_rows w am_refl am_refl no).mp bi)).1
  refine ⟨c,hc,nc,d,k,g,cc,hd,nd,hk,nk,hg,ng,?_,?_⟩
  · intro n y hn cn dst
    obtain ⟨x,src⟩ := bo_exists w left (rc_null am_refl) hn
    obtain ⟨z,kx,nz⟩ := early n x hn cn src
    have xy := (bo_sum_iff w left right).mpr eq n x y hn (pos n c hn hc nc cn) src dst
    exact ⟨z,am_move w kx am_refl xy am_refl,nz⟩
  intro n y hn dn dst
  obtain ⟨x,src⟩ := bo_exists w (bo_sum_data w left) (rc_null am_refl) hn
  obtain ⟨z,r,nn,gx,zr⟩ := late n x hn dn src
  have xy := (bo_total_iff w left right).mpr eq n x y hn (pos n d hn hd nd dn) src dst
  exact ⟨z,r,nn,am_move w gx am_refl xy am_refl,zr⟩

#print axioms byw_factors
#print axioms byw_filters
#print axioms byw_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
