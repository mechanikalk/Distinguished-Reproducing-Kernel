import SignedColUnique

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

theorem hs_col_level (s : hs_local_plane Q e o f R)
    (nk : ¬ Origin Q k) (r : Radial Q k t) (xt : Q x t) (yt : Q y t) :
    Same Q k x y := by
  obtain ⟨_,_,h,kt⟩ := hs_shift_orbit s nk (fun z => z _ (s.1 _ _ xt)) (rw_align r)
  exact rsl_read s.1 (rb_shift_back h) kt (rb_shift_meet s.1 xt yt)

/-- If the line through a blank in one direction misses a
    prescribed level, the two directions are aligned. -/
theorem hs_col_zero_miss (s : hs_local_plane Q e o f R)
    (nk : ¬ Origin Q k) (nl : ¬ Origin Q l)
    (miss : ¬ ∃ z, sx_quiet Q k z ∧ Same Q l y z) : Aligned Q k l := by
  obtain ⟨p,np,_,kp,_⟩ := hs_col_perp s nk
  rcases hs_shift_test s nl y with ⟨t,r,yt⟩|qy
  · have nt : ¬ Origin Q t := fun h => h _ (s.1 _ _ yt)
    have pt : sx_quiet Q p t := by
      intro u ru tu
      exact miss ⟨u,hs_col_right s kp np (rw_align ru),
        hs_col_level s nl r yt (s.1 _ _ tu)⟩
    have kt := hs_shift_silent s np nk kp (hs_shift_empty s nt pt)
    exact hs_col_join s nt kt (total_aligned_flip (rw_align r))
  exact (miss ⟨o,fun t _ => s.2.1 t,hs_col_equal qy (fun t _ => s.2.1 t)⟩).elim

/-- For two nonzero readings the absence of a meeting point is
    exactly the negative clause in radial alignment of the probes. -/
theorem hs_col_disjoint (s : hs_local_plane Q e o f R)
    (nk : ¬ Origin Q k) (nl : ¬ Origin Q l)
    (miss : ¬ ∃ z, Same Q k x z ∧ Same Q l y z) : Aligned Q k l := by
  rcases hs_shift_test s nk x with ⟨t,r,xt⟩|qx
  · rcases hs_shift_test s nl y with ⟨u,v,yu⟩|qy
    · have tu : Radial Q t u := by
        right
        rintro ⟨z,tz,uz⟩
        exact miss ⟨z,hs_col_level s nk r xt (s.1 _ _ tz),
          hs_col_level s nl v yu (s.1 _ _ uz)⟩
      have kt := hs_col_join s (fun h => h _ (s.1 _ _ xt)) (rw_align r) (rw_align tu)
      exact hs_col_join s (fun h => h _ (s.1 _ _ yu)) kt (total_aligned_flip (rw_align v))
    exact total_aligned_flip (hs_col_zero_miss s nl nk (y := x)
      (fun ⟨z,qz,xz⟩ => miss ⟨z,xz,hs_col_equal qy qz⟩))
  exact hs_col_zero_miss s nk nl (y := y)
    (fun ⟨z,qz,yz⟩ => miss ⟨z,hs_col_equal qx qz,yz⟩)

/-- A single class of readings is carried exactly, with its
    target direction at first allowed to depend on the class. -/
theorem hs_col_class (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x)
    (g : hs_col_action Q G) (nk : ¬ Origin Q k) (xu : G x u) :
    ∃ l, ¬ Origin Q l ∧ ∀ {y v}, G y v → (Same Q k x y ↔ Same Q l u v) := by
  obtain ⟨a,b,apart,xa,xb⟩ := hs_col_pair s hom nk x
  obtain ⟨c,ac⟩ := g.1 a
  obtain ⟨d,bd⟩ := g.1 b
  have cd : ¬ SameRow Q c d := fun eq => apart ((hs_col_transport s hom g ac bd).mpr eq)
  obtain ⟨j,nj,_,sjd⟩ := (hs_col_iff s).mp (hs_col_total s hom c d)
  have ab := link (flip xa) xb
  have move {y v : X} (yv : G y v) : Same Q k a y ↔ Same Q j c v :=
    (hs_col_line s hom nk apart ab).symm.trans
      ((g.2.2 ac bd yv).trans (hs_col_line s hom nj cd sjd))
  have cu := (move xu).mp (flip xa)
  exact ⟨j,nj,fun yv => ⟨fun h => link (flip cu) ((move yv).mp (link (flip xa) h)),
    fun h => link xa ((move yv).mpr (link cu h))⟩⟩

/-- All levels along a direction go to levels along one direction.
    This is a consequence of the symmetry of triples alone on the site. -/
theorem hs_col_direction (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x)
    (g : hs_col_action Q G) (nk : ¬ Origin Q k) :
    ∃ l, ¬ Origin Q l ∧ ∀ {x y u v}, G x u → G y v → (Same Q k x y ↔ Same Q l u v) := by
  obtain ⟨a,oa⟩ := g.1 o
  obtain ⟨l,nl,first⟩ := hs_col_class s hom g nk oa
  refine ⟨l,nl,?_⟩
  intro x y u v xu yv
  rcases hs_shift_test s nk x with ⟨t,r,xt⟩|qx
  · obtain ⟨j,nj,other⟩ := hs_col_class s hom g nk xu
    have lj : Aligned Q l j := by
      apply hs_col_disjoint s nl nj (x := a) (y := u)
      rintro ⟨b,ab,ub⟩
      obtain ⟨z,zb⟩ := g.2.1 b
      have ox := link ((first zb).mpr ab) (flip ((other zb).mpr ub))
      exact s.2.1 t ((ox t r).mpr xt)
    obtain ⟨_,_,p,step⟩ := hs_shift_orbit s nl nj lj
    exact (other yv).trans
      ⟨rsl_read s.1 (rb_shift_back p) step,rsl_read s.1 p step⟩
  have ox : Same Q k o x := hs_col_equal (fun t _ => s.2.1 t) qx
  have au := (first xu).mp ox
  exact ⟨fun h => link (flip au) ((first yv).mp (link ox h)),
    fun h => link (flip ox) ((first yv).mpr (link au h))⟩

#print axioms hs_col_level
#print axioms hs_col_zero_miss
#print axioms hs_col_disjoint
#print axioms hs_col_class
#print axioms hs_col_direction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
