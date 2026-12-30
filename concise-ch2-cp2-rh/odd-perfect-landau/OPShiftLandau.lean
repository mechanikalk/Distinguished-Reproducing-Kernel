import OPShiftOrigin

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Escaping all chains from a bounded initial segment is exactly
    the prime norm question. A chain is allowed any recovered length.
    There is no primality requirement on the escaping input's norm. -/
theorem op_shift_landau (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    (∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
    (∀ b, rc_count Q e o b → ∃ x, OPShiftNode Q e o d x ∧
      ∀ y k, rc_count Q e o y → Within Q e o y b → rc_count Q e o k →
        ¬ OPShiftPath Q e o d o y x k) := by
  constructor
  · intro many b hb
    have one := count_one w
    obtain ⟨t,be⟩ := (an_group w).reversible.toProbeSum.total b e
    obtain ⟨x,a,n,hx,tx,xx,ae,hp⟩ := many t (rc_succ hb be)
    have ex := op_limit_strict w one hx ⟨b,hb,an_swap w be⟩ tx
    have nx := op_pow_positive w ex
    have dx := (cd_decide w (rc_succ one two) hx).resolve_right fun odd => read_no_back w ex
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ((op_square_odd w two hx odd xx ae).2.mp hp)⟩
    have xn := op_limit_strict w hx hp.1
      (divisor_within w hx (aq_live w xx nx nx) ⟨x,hx,xx⟩) ⟨e,one,am_one_live w,ae⟩
    refine ⟨x,⟨hx,dx,a,n,n,xx,ae,hp,xn,cd_self w hp.1⟩,?_⟩
    intro y k _ yb _ path
    rcases op_shift_last path with ⟨xy,_⟩|⟨u,_,_,edge,_⟩
    · exact read_no_back w (op_limit_strict w hb hx ⟨e,one,be⟩ tx)
        (within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xy⟩ yb)
    exact op_shift_stop w two xx ae hp edge am_refl
  intro escape b hb
  obtain ⟨x,node,miss⟩ := escape b hb
  obtain ⟨y,c,r,k,start,yy,ce,prime,hk,path⟩ := op_shift_origin w two node
  exact ⟨y,c,r,start.1,(op_bound w start.1 hb).resolve_left
    (fun yb => miss y k start.1 yb hk path),yy,ce,prime⟩

#print axioms op_shift_landau
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
