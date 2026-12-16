import ReturnBareSum

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
theorem ls_laws (w : ls_marked Q e o f M D) : SumLaws Q o :=
  cf_addition (cf_unmarked (pure_back_frames.mp (ls_frame.mp ⟨f,D,w⟩).1)).2.2.2

theorem ls_add_radial (w : ls_marked Q e o f M D) (rb : Radial Q e b)
    (h : ls_add Q e o M a b z) : Radial Q e z := by
  rcases h with ⟨_,eq⟩|⟨H,J,t,u,p,_,_,ru,_,_,uz⟩
  · exact eq ▸ rb
  exact ent_radial (ls_base w) ((cpx_pairs (ls_base w)).1 _ _ p) uz ru

theorem ls_sum (w : ls_marked Q e o f M D)
    (ra : Radial Q e a) (rb : Radial Q e b) :
    ∃ z, Radial Q e z ∧ ls_add Q e o M a b z ∧ ∀ t, ls_add Q e o M a b t → t=z := by
  obtain ⟨A,Y,R,F,E,I,O,s,d,de,_,p,_,all⟩ := ls_chart w
  have base := ls_base w
  obtain ⟨u,au⟩ := d.left a
  obtain ⟨v,bv⟩ := d.left b
  obtain ⟨c,uv⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (ent_forward base s d de p ra au) (ent_forward base s d de p rb bv)
  obtain ⟨z,zc,_,r⟩ := d.flip.ray de ((p.incidence.projective_plus p.moves _ _ _).mpr uv).2.2.1
  have rz := (lm_twist_ray base.1 s).mp r
  have val := (all a b z u v c ra rb rz au bv zc).2.mpr uv
  refine ⟨_,rz,val,?_⟩
  intro t test
  exact ent_row_pin base rz ((ls_laws w).single ((ls_add_intrinsic w ra rb rz).mp val)
    ((ls_add_intrinsic w ra rb (ls_add_radial w rb test)).mp test))

/-- The opposite extracted from incidence alone is the additive inverse. -/
theorem ls_neg (w : ls_marked Q e o f M D) (rb : Radial Q e b) :
    ∃ i, Radial Q e i ∧ mg_opposite Q b i ∧ ls_add Q e o M b i o ∧
      ls_add Q e o M i b o ∧ ∀ j, mg_opposite Q b j → j=i := by
  have fr := (ls_frame.mp ⟨f,D,w⟩).1
  have eq := mg_negative (ls_input.mp ⟨e,o,M,f,D,w⟩) fr
  have pair := cf_opposite (cf_unmarked (pure_back_frames.mp fr)).2.2.2
  obtain ⟨i,bi⟩ := pair.1.1.1 b
  have ri := ent_radial (ls_base w) pair.1 bi rb
  have ro : Radial Q e o := zero_axis (ls_laws w).origin
  exact ⟨_,ri,(eq _ _).mpr bi,(ls_add_intrinsic w rb ri ro).mpr bi,
    (ls_add_intrinsic w ri rb ro).mpr (pair.2 bi),
    fun _ bj => ent_row_pin (ls_base w) ri (sc_row pair.1 bi ((eq _ _).mp bj))⟩

def ls_sub (Q : X → X → Prop) (e o : X) (M : X → X → Prop) (a b z : X) :=
  ∃ i, mg_opposite Q b i ∧ ls_add Q e o M a i z

/-- Subtraction returns the unique z with z + b = a. -/
theorem ls_difference (w : ls_marked Q e o f M D)
    (ra : Radial Q e a) (rb : Radial Q e b) :
    ∃ z, Radial Q e z ∧ ls_sub Q e o M a b z ∧ ls_add Q e o M z b a ∧
      (∀ t, ls_sub Q e o M a b t → t=z) ∧
      ∀ t, Radial Q e t → ls_add Q e o M t b a → t=z := by
  obtain ⟨i,ri,neg,_,ib,pin⟩ := ls_neg w rb
  obtain ⟨z,rz,az,only⟩ := ls_sum w ra ri
  obtain ⟨t,rt,zt,_⟩ := ls_sum w rz rb
  have l := ls_laws w
  have a0 := (l.reversible.zero l.origin a).2
  have nz := (ls_add_intrinsic w ri rb (zero_axis l.origin)).mp ib
  have sum := (ls_add_intrinsic w ra ri rz).mp az
  have eq := ent_row_pin (ls_base w) rt
    (l.assoc sum nz ((ls_add_intrinsic w rz rb rt).mp zt) a0)
  have back : ls_add Q e o M z b a := eq.symm ▸ zt
  refine ⟨z,rz,⟨i,neg,az⟩,back,?_,?_⟩
  · rintro u ⟨j,bj,aj⟩
    exact only u (pin j bj ▸ aj)
  intro u ru ub
  obtain ⟨v,rv,bv,_⟩ := ls_sum w rb rz
  obtain ⟨k,rk,bk,_⟩ := ls_sum w rb ru
  have x := (ls_add_intrinsic w rb rz rv).mp bv
  have y := (ls_add_intrinsic w rb ru rk).mp bk
  have va := l.comm x ((ls_add_intrinsic w rz rb ra).mp back)
  have ka := l.comm y ((ls_add_intrinsic w ru rb ra).mp ub)
  exact ent_row_pin (ls_base w) rz (l.cancel x y (fun j => (va j).trans (ka j).symm))

#print axioms ls_laws
#print axioms ls_add_radial
#print axioms ls_sum
#print axioms ls_neg
#print axioms ls_sub
#print axioms ls_difference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
