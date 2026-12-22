import OPResidueGap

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


/-- With σ(n) = r^k u, n = ux and x returning to one modulo r,
    the same small divisor y works at every factorization r−1 = 2^t h.
    Its own reading divides u. -/
theorem op_residue_parts (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (pow : rpow_at Q e o r k a) (read : DivisorRead Q e o n c s)
    (odd : ¬ CountDvd Q e o d n) (os : ¬ CountDvd Q e o d s)
    (hu : rc_count Q e o u) (ne : ¬ SameRow Q u e) (au : am_mul Q e o a u s)
    (hx : rc_count Q e o x) (xe : CongruentCount Q e o r x e)
    (ux : am_mul Q e o u x n) :
    ∃ y b i f' j v, am_mul Q e o y b n ∧ DivisorRead Q e o y i f' ∧
      DivisorRead Q e o b j v ∧ am_mul Q e o f' v s ∧
      (¬ CountDvd Q e o r f') ∧ OPResiduePart Q e o r b ∧ CountDvd Q e o f' u ∧
      Smaller Q e o y u ∧ ∀ l t Z h, IntrinsicSum Q l e r → rpow_at Q e o d t Z →
        am_mul Q e o Z h l → rc_count Q e o h →
        ∃ A B C g, rpow_at Q e o y h A ∧ rpow_at Q e o u h B ∧ rpow_at Q e o b h C ∧
          CongruentCount Q e o r C e ∧ CongruentCount Q e o r A B ∧
          rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ IntrinsicSum Q A g B ∧
          CountDvd Q e o r g ∧ Smaller Q e o r B := by
  obtain ⟨y,b,i,f',j,v,yb,first,last,fv,rf,part⟩ := op_residue_split w hr read
  obtain ⟨fu,yu⟩ := op_residue_small w hr pow read ne hu au yb first last fv rf
  obtain ⟨hy,_,hf⟩ := count_read_counts w first.2
  obtain ⟨hb,_,hv⟩ := count_read_counts w last.2
  have ob := fun db => odd (cd_trans w db ⟨y,hy,aq_comm w yb (cd_axis w hb)⟩)
  have ov := fun dv => os (cd_trans w dv ⟨f',hf,aq_comm w fv (cd_axis w hv)⟩)
  have nu : ¬ SameRow Q u o := fun uo => read.1 ((am_zero w ux).mpr (.inl uo))
  refine ⟨y,b,i,f',j,v,yb,first,last,fv,rf,part,fu,yu,?_⟩
  intro l t Z h le dt zh hh
  have nh : ¬ SameRow Q h o := fun ho =>
    hr.2.2.1 (am_rev ((rc_add_zero w ((am_zero w zh).mpr (.inr ho))).mp (an_swap w le)))
  obtain ⟨A,_,ya,_⟩ := rpow_total w (cd_axis w hy) hh
  obtain ⟨B,_,ub,_⟩ := rpow_total w (cd_axis w hu) hh
  obtain ⟨C,_,bc,_⟩ := rpow_total w (cd_axis w hb) hh
  have ce := op_residue_whole w two hr le dt zh last ob ov part bc
  obtain ⟨ab,g,hg,ng,ag,rg,rb⟩ :=
    op_residue_gap w hr hu nu hy first.1 yu hx xe ux yb nh ya ub bc ce
  exact ⟨A,B,C,g,ya,ub,bc,ce,ab,hg,ng,ag,rg,rb⟩

#print axioms op_residue_parts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
