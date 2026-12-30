import BYzScan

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The same ordinates are visited after changing the row names of
    either summand. Only the visited scan indices are needed. -/
theorem byz_root_bound (w : rw_marked Q e o f M D P) {a' B' : X}
    (hp : CountPrime Q e o p) (aa : SameRow Q a a') (bb : SameRow Q B B')
    (root : BYzRoot Q e o p a B u) (other : BYzRoot Q e o p a' B' v) :
    Within Q e o u v := by
  obtain ⟨C,_,row,read⟩ := root
  obtain ⟨D',_,row',read'⟩ := other
  refine bcv_inject (R:=SameRow Q) w read read' ?_ ?_
  · rintro i ⟨hi,ni,ip,hit⟩
    obtain ⟨y,hy,yi⟩ := (rc_cases hi).resolve_left ni
    have yp := bh_up w ⟨e,count_one w,am_one_live w,yi⟩ ip
    obtain ⟨t,ab,yt⟩ := (row i y hy yp yi).mp hit
    exact ⟨i,hi,ni,ip,fun j ij =>
      (row' j y hy yp ((ag_rows w am_refl am_refl ij).mp yi)).mpr
        ⟨t,(ag_rows w aa bb am_refl).mp ab,(bcv_root w hp).2.2 y y t t yt am_refl am_refl⟩,
      am_refl⟩
  exact fun _ _ _ _ _ _ ix jy xy => am_trans ix (am_trans xy (am_rev jy))

theorem byz_root_same (w : rw_marked Q e o f M D P) {a' B' : X}
    (hp : CountPrime Q e o p) (aa : SameRow Q a a') (bb : SameRow Q B B')
    (root : BYzRoot Q e o p a B u) (other : BYzRoot Q e o p a' B' v) :
    SameRow Q u v :=
  count_bound_antisymm w (byz_root_bound w hp aa bb root other)
    (byz_root_bound w hp (am_rev aa) (am_rev bb) other root)

/-- Test the difference between the square and the translated row
    directly. In particular the translation may be negative. -/
theorem byz_root_exists (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a) (hB : Whole Q e o B) :
    ∃ v, BYzRoot Q e o p a B v := by
  have grp := an_group w
  obtain ⟨t,ab⟩ := grp.reversible.toProbeSum.total a B
  have ht := whole_add w ha hB ab
  let C := fun i => ∃ y, rc_count Q e o y ∧ IntrinsicSum Q y e i ∧ BCvRoot Q e o p y t
  have decide : ∀ i, rc_count Q e o i → C i ∨ ¬ C i := by
    intro i hi
    rcases rc_cases hi with io|⟨y,hy,yi⟩
    · exact .inr (fun ⟨_,hu,ui,_⟩ => roc_live w hu ui io)
    obtain ⟨r,hr,yy⟩ := cd_mul w hy hy
    obtain ⟨z,tz⟩ := grp.reversible.onto t r
    rcases bcv_decide w hp (bpo_diff w (.inl hr) ht (an_swap w tz)) with hit|miss
    · exact .inl ⟨y,hy,yi,r,yy,z,tz,hit⟩
    refine .inr ?_
    rintro ⟨u,_,ui,s,uu,v,tv,nv⟩
    have uy := rc_injective w ui yi am_refl
    have vz := grp.cancel tv tz (am_congr w uu yy uy uy)
    obtain ⟨d,b,k,hd,pd,hb,dv,pb⟩ := nv
    exact miss ⟨d,b,k,hd,pd,hb,am_move w dv am_refl vz am_refl,pb⟩
  obtain ⟨v,j,read⟩ := count_read_exists (T:=C) w decide hp.1
  refine ⟨v,C,j,?_,read⟩
  intro i y hy _ yi
  constructor
  · rintro ⟨u,_,ui,ut⟩
    exact ⟨t,ab,(bcv_root w hp).2.2 u y t t ut (rc_injective w ui yi am_refl) am_refl⟩
  rintro ⟨s,ab',ys⟩
  exact ⟨y,hy,yi,(bcv_root w hp).2.2 y y s t ys am_refl (grp.single ab' ab)⟩

theorem byz_root (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a) :
    BYzData Q e o (BYzRoot Q e o p a) := by
  refine ⟨fun _ hB => byz_root_exists w hp ha (.inl hB),?_,
    fun _ _ _ _ _ bb => byz_root_same w hp am_refl bb⟩
  rintro _ _ _ ⟨_,_,_,scan⟩
  exact .inl (count_read_counts w scan).2.1

#print axioms byz_root_bound
#print axioms byz_root_same
#print axioms byz_root_exists
#print axioms byz_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
