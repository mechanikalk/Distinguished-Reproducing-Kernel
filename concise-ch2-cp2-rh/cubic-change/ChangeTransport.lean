import ChangePlane
import ChangeBound

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q R H : X → X → Prop} {e E z r : X}
variable {K L K' L' S : X → X → X → Prop}

/-- The graph alone reads the entire action of a multiplier whenever
    that multiplier occurs as a cubic output at the mark. -/
theorem cc_read_mul (sol : rax_solution Q e K L) (ee : Q e e)
    (hit : cr_graph Q e z e r) (b a : X) :
    cr_graph Q e z b a ↔ cr_mul Q e r b a := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have act := cr_read_action sol ee w
  obtain ⟨p,zp,pe⟩ := (act z e r).mp hit
  have pr := am_congr w (am_one_right w (ad_axis w pe)) pe am_refl am_refl
  apply (act z b a).trans
  apply Iff.trans _ (cr_mul_iff sol ee w r b a).symm
  constructor
  · rintro ⟨_,zq,qb⟩
    exact am_move w qb (am_trans (ac_shift_unique w zq zp am_refl) pr) am_refl am_refl
  exact fun h => ⟨p,zp,am_move w h (am_rev pr) am_refl am_refl⟩

/-- Carry the graph when the marks are allowed to have different names. -/
theorem cc_carry (sol : rax_solution Q e K L) (ee : Q e e)
    (sol' : rax_solution R E K' L') (ee' : R E E) (d : Bridge Q R H) (de : H e E) :
    ir_carry H (cr_graph Q e) (cr_graph R E) := by
  obtain ⟨p,j,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨_,dp⟩ := d.left p
  obtain ⟨_,dj⟩ := d.left j
  have w' := rw_across d de dp dj w
  intro z b a u v t dz db da
  apply (cr_read_action sol ee w z b a).trans
  apply Iff.trans _ (cr_read_action sol' ee' w' u v t).symm
  constructor
  · rintro ⟨r,h,m⟩
    obtain ⟨_,dr⟩ := d.left r
    exact ⟨_,(un_cube d de dp dz dr).mp h,(un_mul d de dp dr db da).mp m⟩
  rintro ⟨r,h,m⟩
  obtain ⟨_,dr⟩ := d.right r
  exact ⟨_,(un_cube d de dp dz dr).mpr h,(un_mul d de dp dr db da).mpr m⟩

/-- An unmarked contact correspondence can be adjusted to carry any
    two specified self-contacts, even with repeated names. -/
theorem cc_remark (d : Bridge Q R H) (ee : Q e e) (EE : R E E) (valid : cr_datum R) :
    ∃ G, Bridge Q R G ∧ G e E := by
  obtain ⟨p,hp⟩ := d.left e
  have all := (polar_select valid).2
  obtain ⟨s,_⟩ := all p ((d.edge hp hp).mp ee)
  obtain ⟨t,_⟩ := all E EE
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨_,_,_,_,_,v,_⟩ := au_criterion.mp (rax_solution_iff.mp t)
  obtain ⟨V,g,pe⟩ := un_orbit w (un_norm w (show rw_at R E from ⟨_,_,_,_,_,v⟩))
  refine ⟨fun x y => ∃ a, H x a ∧ V a y,⟨?_,?_,?_⟩,p,hp,pe⟩
  · intro x
    obtain ⟨a,xa⟩ := d.left x
    obtain ⟨y,ay⟩ := g.left a
    exact ⟨y,a,xa,ay⟩
  · intro y
    obtain ⟨a,ay⟩ := g.right y
    obtain ⟨x,xa⟩ := d.right a
    exact ⟨x,a,xa,ay⟩
  rintro x y u v ⟨_,xa,au⟩ ⟨_,yb,bv⟩
  exact (d.edge xa yb).trans (g.edge au bv)

/-- A coordinate change for two presentations of a common cubic graph. -/
def cc_change (S : X → X → X → Prop) (Q : X → X → Prop) (e : X)
    (R : X → X → Prop) (E : X) : Prop :=
  ∃ H, Bridge Q R H ∧ H e E ∧ ir_carry H S S

/-- A bare contact correspondence suffices, since the marks can be moved
    and the same map then transports every cubic incidence. -/
theorem cc_unmarked (q : cr_presents S e Q) (r : cr_presents S E R) :
    (∃ H, Bridge Q R H) ↔ cc_change S Q e R E := by
  constructor
  · rintro ⟨_,d⟩
    obtain ⟨G,g,de⟩ := cc_remark d q.2.1 r.2.1 r.1
    obtain ⟨s,_⟩ := (polar_select q.1).2 e q.2.1
    obtain ⟨t,_⟩ := (polar_select r.1).2 E r.2.1
    refine ⟨G,g,de,?_⟩
    intro x y z u v a dx dy dz
    exact (q.2.2 x y z).trans
      ((cc_carry s q.2.1 t r.2.1 g de dx dy dz).trans (r.2.2 u v a).symm)
  rintro ⟨H,d,_⟩
  exact ⟨H,d⟩

#print axioms cc_read_mul
#print axioms cc_carry
#print axioms cc_remark
#print axioms cc_change
#print axioms cc_unmarked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
