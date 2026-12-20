import OPLiftGap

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

theorem op_lift_equal (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (pd : IntrinsicSum Q p d g) (pp : am_mul Q e o p p q)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x) (gh : am_mul Q e o g h z)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e s)
    (nx : ¬ SameRow Q x o) (xp : Smaller Q e o x p) :
    CountDvd Q e o q s ↔ SameRow Q b p := by
  have law := an_group w
  have hx := count_add w hh hh dbl
  have nb := roc_live w (count_mul w hx hx xx) ae
  obtain ⟨j,v,pa,bj,eq⟩ := op_lift_gap w two hp pd pp hh dbl gh xx ae zz ce
  constructor
  · intro qs
    have qv := eq.mp qs
    have pb := cd_diff w hp (rc_succ (count_mul w hx hx xx) ae)
      (show CountDvd Q e o p j from ⟨a,count_mul w hx hx xx,pa⟩)
      (cd_trans w ⟨p,hp,pp⟩ qv) (an_swap w bj)
    obtain ⟨m,hm,pm⟩ := id pb
    have mx := (op_small w hx nx xx ae hp hm pm).resolve_left (read_no_back w xp)
    obtain ⟨l,ml⟩ := law.reversible.toProbeSum.total m a
    obtain ⟨u,pl,_⟩ := am_total w (cd_axis w hp) l
    have uv := law.single (ag_distrib w ml pm pa pl) bj
    have div := op_unscale w np hp pp (am_move w pl am_refl am_refl uv) qv
    have nm : ¬ SameRow Q m o := fun mo => nb ((am_zero w pm).mpr (.inr mo))
    obtain ⟨t,ht,te⟩ := (rc_cases hm).resolve_left nm
    have bl := an_swap w (az_rotate w te (an_swap w ae) ml)
    have pt := cd_diff w hp ht pb div bl
    have to' := (hs_row_cases w t o).resolve_right (fun nt => read_no_back w xp
      (within_trans w (divisor_within w hp nt pt) (within_trans w ⟨e,count_one w,te⟩ mx)))
    have em := (rc_add_zero w to').mp (an_swap w te)
    exact am_congr w pm (am_one_right w (cd_axis w hp)) am_refl (am_rev em)
  intro bp
  have ap := (ag_rows w am_refl am_refl bp).mp ae
  have jp := ag_distrib w ap pa (am_one_right w (cd_axis w hp)) pp
  have vq := law.single ((ag_rows w am_refl bp am_refl).mp (an_swap w bj)) jp
  exact eq.mpr (cd_move w (cd_self w (count_mul w hp hp pp)) am_refl (am_rev vq))

#print axioms op_lift_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
