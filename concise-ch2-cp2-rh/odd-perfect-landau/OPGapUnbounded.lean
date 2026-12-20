import OPGapColumn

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

/-- The generated triples use addition, order and row agreement.
    Preserve the bound in both directions, allowing one extra step
    to exclude the odd input one. -/
theorem op_gap_unbounded (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    (∀ m, rc_count Q e o m → ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountPrime Q e o b) ↔
    (∀ m, rc_count Q e o m → ∃ x, rc_count Q e o x ∧ Smaller Q e o m x ∧
      CountEven Q e o x ∧ ¬ OPGapHit Q e o x (OPGapGenerated Q e o)) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  constructor
  · intro many m hm
    obtain ⟨l,me⟩ := plus m e
    obtain ⟨x,a,p,hx,lx,xx,ae,hp⟩ := many l (rc_succ hm me)
    have mx := (op_bound w hx hm).resolve_left
      (fun xm => read_no_back w lx (within_trans w xm ⟨e,count_one w,me⟩))
    have nx : ¬ SameRow Q x o := by
      rintro xo
      obtain ⟨k,hk,nk,mk⟩ := id mx
      exact nk (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hk)
        ((ag_rows w am_refl am_refl xo).mp mk)).2
    have dx := (cd_decide w hd hx).resolve_right
      (fun ox => read_no_back w lx ⟨m,hm,(ag_rows w
        (am_rev ((op_square_odd w two hx ox xx ae).2.mp hp)) am_refl am_refl).mp (an_swap w me)⟩)
    obtain ⟨u,hu,du⟩ := id dx
    exact ⟨x,hx,mx,⟨u,hu,(ri_double w two).mp du⟩,
      (op_gap_column w two hx nx dx xx ae).2.mp ((count_image_prime w hp.1 hp.2.1).mp hp)⟩
  intro many m hm
  obtain ⟨x,hx,mx,⟨u,hu,uu⟩,miss⟩ := many m hm
  have nx : ¬ SameRow Q x o := by
    rintro xo
    obtain ⟨k,hk,nk,mk⟩ := id mx
    exact nk (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hk)
      ((ag_rows w am_refl am_refl xo).mp mk)).2
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ae⟩ := plus a e
  have dx : CountDvd Q e o d x := ⟨u,hu,(ri_double w two).mpr uu⟩
  exact ⟨x,a,b,hx,mx,xx,ae,(count_image_prime w (rc_succ ha ae) (roc_live w ha ae)).mpr
    ((op_gap_column w two hx nx dx xx ae).2.mpr miss)⟩

#print axioms op_gap_unbounded
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
