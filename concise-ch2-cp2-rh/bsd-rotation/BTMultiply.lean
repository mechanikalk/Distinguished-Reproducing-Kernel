import BTRoot

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p x y z : X}

/-- Multiplying by a nonzero square preserves the square test.
    If x t has remainder one then x t² and t have the same remainder. -/
theorem bt_multiply (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (px : ¬ CountDvd Q e o p x) (hy : rc_count Q e o y)
    (root : BTRoot Q e o p x) (xy : am_mul Q e o x y z) :
    BTRoot Q e o p y ↔ BTRoot Q e o p z := by
  refine ⟨fun yes => bt_root_mul w hp root yes xy,?_⟩
  intro hit
  have cop : CountCoprime Q e o x p := by
    rintro a ha ax ⟨k,hk,ak⟩
    rcases hp.2.2.2 a k ha hk ak with ae|ke
    · exact ae
    have ap := am_congr w (am_one_right w (cd_axis w ha)) ak am_refl (am_rev ke)
    exact (px (cd_move w ax ap am_refl)).elim
  obtain ⟨t,ht,v,xt,ve⟩ := count_inverse w hx hp.1 hp.2.1 cop
  obtain ⟨j,hj,tt⟩ := cd_mul w ht ht
  obtain ⟨u,_,xj⟩ := cd_mul w hx hj
  have ut := residue_mul_right w hp.1 hp.2.1 ve ht (am_compose w xt tt xj) am_one_left
  obtain ⟨r,a,hr,rr,au⟩ := bt_root_mul w hp root
    ⟨t,j,ht,tt,residue_refl w hj hp.1 hp.2.1⟩ xj
  have inv : BTRoot Q e o p t := ⟨r,a,hr,rr,residue_trans w hp.1 au ut⟩
  obtain ⟨b,_,zt⟩ := cd_mul w (count_mul w hx hy xy) ht
  have yv := bhc_assoc w (aq_comm w xy (cd_axis w hy)) xt zt
  have vy := aq_comm w yv (am_closed w xt (cd_axis w ht))
  have by' := residue_mul_right w hp.1 hp.2.1 ve hy vy am_one_left
  obtain ⟨s,l,hs,ss,lb⟩ := bt_root_mul w hp hit inv zt
  exact ⟨s,l,hs,ss,residue_trans w hp.1 lb by'⟩

/-- When a product of two nonzero residues is square, both factors give the same test. -/
theorem bt_same (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (px : ¬ CountDvd Q e o p x) (hy : rc_count Q e o y)
    (py : ¬ CountDvd Q e o p y) (xy : am_mul Q e o x y z) (hit : BTRoot Q e o p z) :
    BTRoot Q e o p x ↔ BTRoot Q e o p y :=
  ⟨fun root => (bt_multiply w hp hx px hy root xy).mpr hit,
    fun root => (bt_multiply w hp hy py hx root (aq_comm w xy (cd_axis w hy))).mpr hit⟩

#print axioms bt_multiply
#print axioms bt_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
