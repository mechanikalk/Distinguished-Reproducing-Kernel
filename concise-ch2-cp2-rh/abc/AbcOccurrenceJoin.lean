import AbcSpacingLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b p s z : X}

/-- Translate both multiples by ab. This preserves any prescribed gap
    and makes the two coefficients and the two multiples positive. -/
theorem abc_occurrence_bezout (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (cop : CountCoprime Q e o a b) {g : X} (hg : rc_count Q e o g) :
    ∃ x y u v, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧
      rc_count Q e o y ∧ (¬ SameRow Q y o) ∧
      rc_count Q e o u ∧ (¬ SameRow Q u o) ∧
      rc_count Q e o v ∧ (¬ SameRow Q v o) ∧
      am_mul Q e o a x u ∧ am_mul Q e o b y v ∧
      (IntrinsicSum Q u g v ∨ IntrinsicSum Q v g u) := by
  obtain ⟨i,j,r,t,hi,hj,ai,bj,gap⟩ := abc_gap_exists w ha hb cop hg
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨x,bi⟩ := plus b i
  obtain ⟨y,aj⟩ := plus a j
  have hx := count_add w hb hi bi
  have hy := count_add w ha hj aj
  have nx := abc_add_live w hb hi nb bi
  have ny := abc_add_live w ha hj na aj
  obtain ⟨m,_,ab⟩ := cd_mul w ha hb
  obtain ⟨u,hu,ax⟩ := cd_mul w ha hx
  obtain ⟨v,hv,by'⟩ := cd_mul w hb hy
  have mr := ag_distrib w bi ab ai ax
  have mt := ag_distrib w aj (aq_comm w ab (cd_axis w hb)) bj by'
  exact ⟨x,y,u,v,hx,nx,hy,ny,hu,aq_live w ax na nx,hv,aq_live w by' nb ny,ax,by',
    gap.elim (fun rg => .inl (bezout_translate w rg mr mt))
      (fun tg => .inr (bezout_translate w tg mt mr))⟩

/-- Scale a unit gap between multiples of s and p by z. Both endpoints
    then satisfy g, so closure under count differences gives g z. -/
theorem abc_occurrence_join (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (fresh : ¬ CountDvd Q e o p s) (hz : rc_count Q e o z)
    (sa : am_mul Q e o s z a) (pb : am_mul Q e o p z b)
    (g : X → Prop)
    (diff : ∀ i j h, g i → g h → rc_count Q e o j → IntrinsicSum Q i j h → g j)
    (mul : ∀ i j h, g i → rc_count Q e o j → am_mul Q e o i j h → g h)
    (ga : g a) (gb : g b) : g z := by
  have cop : CountCoprime Q e o s p := by
    rintro d hd ds ⟨q,hq,dq⟩
    rcases hp.2.2.2 d q hd hq dq with de|qe
    · exact de
    have dp := am_congr w (am_one_right w (cd_axis w hd)) dq am_refl (am_rev qe)
    exact (fresh (cd_move w ds dp am_refl)).elim
  obtain ⟨x,y,u,v,hx,_,hy,_,hu,_,hv,_,sx,py,gap⟩ :=
    abc_occurrence_bezout w hs ns hp.1 hp.2.1 cop (count_one w)
  obtain ⟨i,_,zu⟩ := cd_mul w hz hu
  obtain ⟨j,_,zv⟩ := cd_mul w hz hv
  have rz := cd_axis w hz
  have gi := mul a x i ga hx (am_compose w (aq_comm w sa rz) sx zu)
  have gj := mul b y j gb hy (am_compose w (aq_comm w pb rz) py zv)
  have ze := am_one_right w rz
  exact gap.elim (fun ue => diff i z j gi gj hz (ag_distrib w ue zu ze zv))
    (fun ve => diff j z i gj gi hz (ag_distrib w ve zv ze zu))

#print axioms abc_occurrence_bezout
#print axioms abc_occurrence_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
