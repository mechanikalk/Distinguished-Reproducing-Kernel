import OPMirrorPair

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

/-- For an even input, both factors and both gaps are odd. The
    residual gap k is even because qk is the norm of an odd input. -/
theorem op_mirror_pair_parity (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s) (pq : am_mul Q e o p q s)
    (hh : rc_count Q e o h) (hk : rc_count Q e o k)
    (qh : IntrinsicSum Q q h y) (yr : IntrinsicSum Q y r p)
    (h2 : am_mul Q e o h h a) (ae : IntrinsicSum Q a e u) (qk : am_mul Q e o q k u) :
    (¬ CountDvd Q e o d q) ∧ (¬ CountDvd Q e o d p) ∧
      (¬ CountDvd Q e o d h) ∧ (¬ CountDvd Q e o d r) ∧ CountDvd Q e o d k := by
  have hd := rc_succ (count_one w) two
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two (zero e).1 de),
      fun _ _ hr hs => factor_two w hr hs two⟩
  have os : ¬ CountDvd Q e o d s := by
    intro ds
    obtain ⟨j,hj,dj⟩ := cd_diff w hd (count_one w) (cd_trans w dy ⟨y,hy,yy⟩) ds ce
    exact pd.2.2.1 (factor_one w hd hj dj).1
  have oq : ¬ CountDvd Q e o d q :=
    fun dq => os (cd_trans w dq ⟨p,hp,aq_comm w pq (cd_axis w hq)⟩)
  have op' : ¬ CountDvd Q e o d p := fun dp => os (cd_trans w dp ⟨q,hq,pq⟩)
  have oh : ¬ CountDvd Q e o d h := fun dh => oq (cd_diff w hd hq dh dy (an_swap w qh))
  have du := (op_square_odd w two hh oh h2 ae).1
  exact ⟨oq,op',oh,fun dr => op' (cd_add w dy dr yr),
    (count_euclid w pd hq hk qk du).resolve_left oq⟩

/-- A square plus one never contains a second factor of two. -/
theorem op_mirror_pair_once (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hh : rc_count Q e o h) (h2 : am_mul Q e o h h a) (ae : IntrinsicSum Q a e u) :
    ¬ CountDvd Q e o l u := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have nl := roc_live w ht four
  intro lu
  rcases count_square_mod_four w two three four hh h2 with ao|one
  · have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    have ue := residue_add_right w hl nl ao (count_one w) ae oe
    have el : Smaller Q e o e l := ⟨t,ht,roc_live w hd three,an_swap w four⟩
    exact fixed_small_nonmultiple w hl nl (count_one w) (am_one_live w) el
      (residue_dvd_transport w hl ue lu)
  have ud := residue_add_right w hl nl one (count_one w) ae two
  have dl : Smaller Q e o d l := ⟨d,hd,nd,az_rotate w three two four⟩
  exact fixed_small_nonmultiple w hl nl hd nd dl (residue_dvd_transport w hl ud lu)

#print axioms op_mirror_pair_parity
#print axioms op_mirror_pair_once
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
