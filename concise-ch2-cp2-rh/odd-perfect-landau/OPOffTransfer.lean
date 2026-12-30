import OPOffBound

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

/-- Match the old residues at every positive modulus through
    m outside the old multiples image. -/
def OPOffAgreement (Q : X → X → Prop) (e o p m x y : X) : Prop :=
  ∀ r, rc_count Q e o r → (¬ SameRow Q r o) → Within Q e o r m →
    (¬ CountDvd Q e o p r) → CongruentCount Q e o r x y

/-- Immediacy is exactly the ability to enter the old image
    at unbounded inputs while matching all outside observations
    through any prescribed bound. -/
theorem op_off_exact (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p) :
    CountCover Q e o p ↔ ∀ m, rc_count Q e o m →
      ∃ v, rc_count Q e o v ∧ Smaller Q e o x v ∧ Smaller Q e o m v ∧ CountDvd Q e o p v ∧
        OPOffAgreement Q e o p m x v := by
  have ha := count_mul w hx hx xx
  have hp := rc_succ ha ae
  constructor
  · exact fun cover _ hm => op_off_choice w hx hp (roc_live w ha ae) cover hm
  intro many
  obtain ⟨_,_,_,_,pv,same⟩ := many p hp
  exact op_off_back w hx nx xx ae pv same

/-- Remove the old norm while retaining the new input in
    its image. A third class still occurs arbitrarily far out
    while all the chosen bounded tests pass. -/
theorem op_off_transfer (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p) (dx : CountDvd Q e o d x)
    (cover : CountCover Q e o p) (hm : rc_count Q e o m) :
    ∃ y b n z t, rc_count Q e o y ∧ Smaller Q e o x y ∧ Smaller Q e o m y ∧
      CountDvd Q e o d y ∧ am_mul Q e o y y b ∧ IntrinsicSum Q b e n ∧
      CountDvd Q e o p y ∧ OPOffAgreement Q e o p m x y ∧ CountCoprime Q e o p n ∧
      (∀ r, rc_count Q e o r → Within Q e o r m → CountDvd Q e o r n → SameRow Q r e) ∧
      OPGapClear Q e o m y y ∧ (¬ CountCover Q e o n) ∧
      IntrinsicSum Q y i z ∧ am_star Q e o z t ∧
      ∃ u, Gaussian Q e o i u ∧ NormAt Q e o u n ∧
        (¬ Associate Q e o i z u) ∧ ¬ Associate Q e o i t u := by
  have one := count_one w
  have hd := rc_succ one two
  have ha := count_mul w hx hx xx
  have hp := rc_succ ha ae
  have np := roc_live w ha ae
  have xp := within_trans w (count_square_bound w hx xx) (show Within Q e o a p from ⟨e,one,ae⟩)
  have low := divisor_within w hd nx dx
  have pd : ¬ CountDvd Q e o p d := fun hit =>
    read_no_back w ⟨e,one,am_one_live w,ae⟩
      (within_trans w (divisor_within w hp (roc_live w one two) hit)
        (within_trans w low (count_square_bound w hx xx)))
  obtain ⟨s,mp⟩ := (an_group w).reversible.toProbeSum.total m p
  have hs := count_add w hm hp mp
  have ms : Within Q e o m s := ⟨p,hp,mp⟩
  have ps : Within Q e o p s := ⟨m,hm,an_swap w mp⟩
  obtain ⟨v,hv,xv,_,pv,first⟩ := (op_off_exact w hx nx xx ae).mp cover s hs
  have dv := residue_dvd_transport w hd
    (first d hd (roc_live w one two) (within_trans w low (within_trans w xp ps)) pd) dx
  have nv : ¬ SameRow Q v o := by
    obtain ⟨g,hg,_,xg⟩ := xv
    exact fun vo => nx (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl vo).mp xg)).1
  obtain ⟨l,_,vv⟩ := cd_mul w hv hv
  obtain ⟨q,le⟩ := (an_group w).reversible.toProbeSum.total l e
  obtain ⟨y,b,n,z,t,_,hy,sy,dy,yy,be,yi,zt,_,_,_,_,miss,clear,last⟩ :=
    op_face_transfer w hi two hv nv vv le dv hs
  have xy := (op_bound w hy hx).resolve_left (fun yx =>
    read_no_back w sy (within_trans w yx (within_trans w xp ps)))
  have py := residue_dvd_transport w hp (last p hp np ps) pv
  have same : OPOffAgreement Q e o p m x y := fun r hr nr rm pr =>
    residue_trans w hr (first r hr nr (within_trans w rm ms) pr)
      (last r hr nr (within_trans w rm ms))
  obtain ⟨cop,avoid⟩ := op_off_read w hx nx xx ae hy yy be py same
  have my := op_off_bound w two hx nx xx ae dx hy xy hm same
  have ny : ¬ SameRow Q y o := by
    obtain ⟨g,hg,_,xg⟩ := xy
    exact fun yo => nx (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl yo).mp xg)).1
  refine ⟨y,b,n,z,t,hy,xy,my,dy,yy,be,py,same,cop,avoid,?_,miss,yi,zt,
    op_face_split w hi two hy ny yy be dy yi zt miss⟩
  intro u g j k h hu yu uy hg ng hj hk kg hj' state
  have sg := clear u g j k h hu yu uy hg ng hj hk kg hj' state
  exact (op_bound w hg hm).resolve_left (fun gm => read_no_back w sg (within_trans w gm ms))

#print axioms OPOffAgreement
#print axioms op_off_exact
#print axioms op_off_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
