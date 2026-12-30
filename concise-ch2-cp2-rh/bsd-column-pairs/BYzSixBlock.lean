import BYzSixBase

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

/-- A subcollection of one cube label has at most three entries,
    by the existing bound for the cubic with both constants zero. -/
theorem byz_six_block (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (ht : Whole Q e o t) (read : CountRead Q e o C p a b)
    (sub : ∀ i, BQSeen Q e o C p i → BYzSixBlock Q e o p t i) :
    Within Q e o a v := by
  obtain ⟨j,k,all⟩ := count_read_exists (T:=BYzSixBlock Q e o p t)
    w (fun _ hi => byz_six_decide w hp ht hi) hp.1
  have row : BCvRow Q e o p (BYzSixBlock Q e o p t) (fun x => BCvValue Q e o o o p x t) := by
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    intro i x hx _ xi
    constructor
    · rintro ⟨y,r,_,yi,cube,rt⟩
      exact bcv_value_move w
        (show BCvValue Q e o o o p y t from ⟨r,o,r,r,cube,am_zero_left,(zero r).2,(zero r).2,rt⟩)
        (rc_injective w yi xi am_refl) am_refl
    rintro ⟨r,s,l,n,cube,ox,rs,lo,nt⟩
    have so := am_congr w ox am_zero_left am_refl am_refl
    have rn := am_trans ((rc_add_zero w so).mp rs) ((rc_add_zero w am_refl).mp lo)
    exact ⟨x,r,hx,xi,cube,bv_at_move w nt (am_rev rn) am_refl⟩
  refine within_trans w (bcv_inject (R:=SameRow Q) w read all ?_ ?_)
    (bcv_at_most_three w hp (.inl (rc_null am_refl)) row all two three)
  · intro i seen
    obtain ⟨x,r,hx,xi,cube,rt⟩ := sub i seen
    exact ⟨i,seen.1,seen.2.1,seen.2.2.1,fun _ ij =>
      ⟨x,r,hx,(ag_rows w am_refl am_refl ij).mp xi,cube,rt⟩,am_refl⟩
  exact fun _ _ _ _ _ _ ix jy xy => am_trans ix (am_trans xy (am_rev jy))

/-- Equal readings of scaled squares force a zero difference or
    a zero sum, after cancellation of the given nonzero row B. -/
theorem byz_six_sign (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hB : Whole Q e o B) (non : ¬ BVNull Q e o p B)
    (hx : Whole Q e o x) (hy : Whole Q e o y)
    (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b)
    (ba : am_mul Q e o B a r) (bb : am_mul Q e o B b s)
    (rc : BVAt Q e o p r c) (sc : BVAt Q e o p s c)
    (xt : IntrinsicSum Q x t o) : BVAt Q e o p y x ∨ BVAt Q e o p y t := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨d,xd⟩ := grp.reversible.onto x y
  obtain ⟨l,xy⟩ := grp.reversible.toProbeSum.total x y
  have hd := bpo_diff w hy hx (an_swap w xd)
  have hl := whole_add w hx hy xy
  obtain ⟨z,dl,_⟩ := am_total w (am_star_axis w (whole_real w hd)) l
  have az := bp_square_gap w xx yy xy xd dl
  obtain ⟨g,bz,_⟩ := am_total w (am_star_axis w (whole_real w hB)) z
  have ng := bv_blank w (bv_diff w hp rc sc (ag_distrib w az ba bz bb) (zero c).2)
  have nz := (bcv_null_factors w hp hB (whole_mul w hd hl dl) bz ng).resolve_left non
  rcases bcv_null_factors w hp hd hl dl nz with nd|nl
  · exact .inl ⟨d,xd,nd⟩
  exact .inr ⟨l,az_rotate w (an_swap w xt) xy (zero y).1,nl⟩

#print axioms byz_six_block
#print axioms byz_six_sign

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
