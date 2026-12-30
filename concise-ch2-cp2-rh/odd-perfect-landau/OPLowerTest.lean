import OPLiftEqual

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

/-- At the lower root of the lifted reading, division by p+2
    detects exactly the primes which are themselves an even input norm. -/
theorem op_lower_test (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (root : TurnRoot Q e o p) (pd : IntrinsicSum Q p d g) (pp : am_mul Q e o p p q) :
    ∃ y c s j, rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ am_mul Q e o y y c ∧
      IntrinsicSum Q c e s ∧ CountDvd Q e o q s ∧ IntrinsicSum Q y y j ∧
      Smaller Q e o j q ∧
      (∀ z a b k, rc_count Q e o z → am_mul Q e o z z a → IntrinsicSum Q a e b →
        CountDvd Q e o q b → IntrinsicSum Q z z k → Smaller Q e o k q → SameRow Q z y) ∧
      (CountDvd Q e o g y ↔ ∃ x a, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧
        CountDvd Q e o d x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e p) := by
  obtain ⟨y,c,s,j,hy,ny,yy,ce,qs,dy,jq,only⟩ := op_lower_root w two hp odd root pp
  have plus := (an_group w).reversible.toProbeSum.total
  refine ⟨y,c,s,j,hy,ny,yy,ce,qs,dy,jq,only,?_,?_⟩
  · rintro ⟨h,hh,gh⟩
    obtain ⟨x,dbl⟩ := plus h h
    have hx := count_add w hh hh dbl
    have nx : ¬ SameRow Q x o := fun xo => ny ((am_zero w gh).mpr (.inr
      (ro_proper w (roc_nonnegative w hh) (roc_nonnegative w hh)
        ((ag_rows w am_refl am_refl xo).mp dbl)).1))
    obtain ⟨a,_,xx⟩ := cd_mul w hx hx
    obtain ⟨b,ae⟩ := plus a e
    have xp := op_lower_back w two hp.1 hp.2.1 pd pp dbl gh dy hh jq
    have bp := (op_lift_equal w two hp.1 hp.2.1 pd pp hh dbl gh xx ae yy ce nx xp).mp qs
    exact ⟨x,a,hx,nx,⟨h,hh,(ri_double w two).mpr dbl⟩,xx,(ag_rows w am_refl am_refl bp).mp ae⟩
  rintro ⟨x,a,_,nx,⟨h,hh,dh⟩,xx,ae⟩
  have dbl := (ri_double w two).mp dh
  obtain ⟨z,hz,gh⟩ := cd_mul w (count_add w hp.1 (rc_succ (count_one w) two) pd) hh
  obtain ⟨k,dz⟩ := plus z z
  have kq := op_lower_forward w two hp.1 hp.2.1 pd pp dbl gh dz hh nx xx ae
  have xp := op_lower_back w two hp.1 hp.2.1 pd pp dbl gh dz hh kq
  obtain ⟨l,_,zz⟩ := cd_mul w hz hz
  obtain ⟨v,le⟩ := plus l e
  have qv := (op_lift_equal w two hp.1 hp.2.1 pd pp hh dbl gh xx ae zz le nx xp).mpr am_refl
  exact ⟨h,hh,am_move w gh am_refl am_refl (only z l v k hz zz le qv dz kq)⟩

#print axioms op_lower_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
