import OPInsideEnd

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

/-- Unbounded failure of divisibility is exactly the fourth
    problem. The right hand side uses only two finite products. -/
theorem op_inside_landau (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e h) :
    (∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
    (∀ i, rc_count Q e o i → ∃ m L G W k u x a n s g,
      rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ Smaller Q e o i m ∧ am_mul Q e o m m L ∧
      OPGridRun Q e o (OPGridDist Q e o m) L G W ∧ rc_count Q e o W ∧ (¬ SameRow Q W o) ∧
      OPBatch Q e o d o k u ∧ Within Q e o k m ∧ am_mul Q e o d k x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ am_mul Q e o t n s ∧
      am_mul Q e o h L g ∧ Within Q e o s g ∧ ¬ CountDvd Q e o u W) := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hh := rc_succ (rc_succ ht four) five
  constructor
  · intro many i hi
    obtain ⟨j,ie⟩ := (an_group w).reversible.toProbeSum.total i e
    obtain ⟨x,a,n,hx,jx,xx,ae,hp⟩ := many j (rc_succ hi ie)
    have ix := op_limit_strict w hi hx ⟨e,count_one w,ie⟩ jx
    have ex := op_limit_strict w (count_one w) hx ⟨i,hi,an_swap w ie⟩ jx
    have nx : ¬ SameRow Q x o := fun xo => read_no_back w ex
      ⟨e,count_one w,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
    have even := (cd_decide w hd hx).resolve_right fun odd => read_no_back w ex
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ((op_square_odd w two hx odd xx ae).2.mp hp)⟩
    obtain ⟨k,hk,dk⟩ := id even
    have nk : ¬ SameRow Q k o := fun ko => nx ((am_zero w dk).mpr (.inr ko))
    have kx : Within Q e o k x := ⟨k,hk,(ri_double w two).mp dk⟩
    obtain ⟨u,prod⟩ := op_batch_exists w hd (rc_null am_refl) hk
    obtain ⟨z,aa⟩ := (an_group w).reversible.toProbeSum.total a a
    obtain ⟨G,W,_,_,run,hW,nW,_⟩ := op_grid_exists w hx nx xx aa
    obtain ⟨s,_,tn⟩ := cd_mul w ht hp.1
    obtain ⟨g,_,gl⟩ := cd_mul w hh (count_mul w hx hx xx)
    have sg := op_inside_end w two three four five hx nx even xx ae tn gl
    refine ⟨x,a,G,W,k,u,x,a,n,s,g,hx,nx,ix,xx,run,hW,nW,prod,kx,dk,xx,ae,tn,gl,sg,?_⟩
    exact (op_inside_batch w two three four five hx nx xx run hW nW prod kx dk xx ae tn gl sg).mpr
      ⟨k,x,a,n,⟨hk,nk,o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩,dk,
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩,xx,ae,hp⟩
  intro many i hi
  obtain ⟨m,L,G,W,k,u,x,a,n,s,g,hm,nm,im,mm,run,hW,nW,prod,km,dk,xx,ae,tn,gl,sg,diff⟩ := many i hi
  obtain ⟨j,b,c,v,band,dj,mb,bb,ce,hv⟩ :=
    (op_inside_batch w two three four five hm nm mm run hW nW prod km dk xx ae tn gl sg).mp diff
  have hb := count_mul w hd band.1 dj
  exact ⟨b,c,v,hb,(op_bound w hb hi).resolve_left
    (fun bi => read_no_back w im (within_trans w mb bi)),bb,ce,hv⟩

#print axioms op_inside_landau
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
