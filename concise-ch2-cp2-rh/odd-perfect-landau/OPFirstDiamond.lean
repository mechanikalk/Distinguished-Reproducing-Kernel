import OPSilentPeak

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

/-- At a first encounter, agreement of amplitudes at each divisor
    suffices. A strict cofactor supplies a path of different norm
    through the very same divisor, at the given shift. -/
theorem op_first_diamond (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (rt : Aligned Q e t) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (even : CountEven Q e o x) (xi : IntrinsicSum Q x i z) (first : OPFirstRow Q e o i x p) :
    OPColumnReturn Q e i x p ↔
      ∀ g h u y j v k, Divides Q e o i u z →
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t g u y j →
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t h u v k →
        SameRow Q y v := by
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have nb := roc_live w ha ae
  refine ((op_first_row_whole w hi hx xx ae first).trans
    (count_image_prime w (rc_succ ha ae) nb).symm).trans ?_
  constructor
  · exact fun prime _ _ _ _ _ _ _ uz path _ =>
      (op_via_obstruction w hi path uz ((op_line w hi hx xx ae xi).2.2.mp prime)).elim
  intro agree
  obtain ⟨l,hl,ll⟩ := even
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have dx : CountDvd Q e o d x := ⟨l,hl,(ri_double w two).mpr ll⟩
  obtain ⟨hp,xp,q,hq,pq⟩ := (op_first_row_test w hi two hx dx xx ae).mp first
  have large := op_large w hx nx xx ae hp xp hq pq
  rcases hs_row_cases w q e with qe|ne
  · exact large.2.2.2.mpr qe
  have nq := fun qo => nb ((am_zero w pq).mpr (.inr qo))
  obtain ⟨r,hr,s,hs,rs⟩ := count_prime_factor w hq nq ne
  obtain ⟨m,_,pr⟩ := cd_mul w hp.1 hr.1
  obtain ⟨g,h,u,hg,hh,gp,hr',gh,uz⟩ :=
    (op_pair w hi hx xx ae xi hp.1 hr.1 pr).mp ⟨s,hs,am_compose w pr rs pq⟩
  obtain ⟨_,_,_,_,⟨y,j,left⟩,⟨v,k,right⟩,compare⟩ :=
    op_row_diamond w hi rt (count_prime_norm w hi hp hg gp) (count_prime_norm w hi hr hh hr') gp hr' gh
  have eq := (compare y j v k left right).1.mp (agree g h u y j v k uz left right)
  exact (large.2.1 (cd_move w (show CountDvd Q e o r q from ⟨s,hs,rs⟩) (am_rev eq) am_refl)).elim

#print axioms op_first_diamond
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
