import BYfBand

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

/-- Descend on the count left when p is removed from n. Each
    doubling strictly decreases it. If 2p exceeds n, no positive
    spacing can trigger the recursive comparison. -/
theorem byf_cost (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : Whole Q e o k) (hc : rc_count Q e o c) (hr : rc_count Q e o r)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n s)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (cover : BACovers Q e o r h) (cut : BACovers Q e o t h)
    (sparse : ∀ i v y, rc_count Q e o i → Within Q e o t i →
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o i v →
      am_mul Q e o c v y → Within Q e o y i)
    (nz : ¬ SameRow Q n o) (two : IntrinsicSum Q e e δ)
    (rest : BOScan Q e o (BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n) o n a)
    (dk : am_mul Q e o δ k z) (za : am_mul Q e o z a x) :
    BYfHigh Q e o F r n k c ∨ Within Q e o x s := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  obtain ⟨b,hb,eb⟩ := be_pos w hn nz
  have bands : ∀ d, rc_count Q e o d → ∀ j p l, rpow_at Q e o δ j p →
      IntrinsicSum Q j δ l → IntrinsicSum Q p d n → BYfBand Q e o F r n k c h p l s := by
    intro d hd'
    refine row_count_descent w (fun d => ∀ j p l, rpow_at Q e o δ j p →
      IntrinsicSum Q j δ l → IntrinsicSum Q p d n → BYfBand Q e o F r n k c h p l s) ?_ hd'
    intro d _ ih j p l pow jl pd
    have hp := bmo_count w hd pow
    obtain ⟨u,lu⟩ := plus l e
    obtain ⟨q,pp⟩ := plus p p
    refine byf_band w data hk hc hr hn nn ht nt hh nh cover cut sparse two pow jl lu pp ?_
    rcases bds_bound w (.inl (count_add w hp hp pp)) hn with nq|⟨v,hv,qv⟩
    · intro i a b z x hi ni iq bn _ _ _
      have qb := be_mono w (count_add w hp hp pp) (be_pos w hi ni)
        (am_one_right w (cd_axis w (count_add w hp hp pp))) (aq_comm w iq (cd_axis w (count_add w hp hp pp)))
      exact (read_no_back w nq (within_trans w qb bn)).elim
    obtain ⟨m,pv⟩ := plus p v
    have md := grp.cancel (az_rotate w pp pv qv) pd am_refl
    have vd := (ag_rows w am_refl am_refl md).mp (an_swap w pv)
    obtain ⟨j',jj⟩ := plus j e
    exact ih v hv ⟨p,hp,bmo_live w (ri_two_live w two) pow,vd⟩ j' q u
      (rpow_succ pow jj ((ri_double w two).mpr pp))
      (an_swap w ((rc_add_step w jj (an_swap w jl)).mpr lu)) qv
  exact bands b hb o e δ ((rpow_zero_iff w (cd_axis w hd) am_refl).mpr am_refl)
    (grp.reversible.toProbeSum.zero (ra_origin w) δ).1 eb n a n z x hn nz
    (am_one_right w (cd_axis w hn)) (bo_inside w) rest dk za

#print axioms byf_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
