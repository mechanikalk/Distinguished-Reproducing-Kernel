import ReturnReflexForce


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

theorem rf_witness (p : Spine Q e f o) (anc : Anchor Q e) (nx : ¬ Origin Q x) :
    ∃ k z, Area Q e f x k z ∧ ¬ Origin Q z := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨a,b,gx⟩ := p.cover x
  rcases p.split gx.1 with oa|na
  · have eq := p.pin oa
    subst a
    obtain ⟨_,n,_,rn,_,hn⟩ := id anc
    obtain ⟨k,gk⟩ := p.incidence.make p.moves rn (show Radial Q e e from .inl rfl)
    refine ⟨k,b,(area_sum_columns p anc gx gk hn b).mpr
      (op.commute p.origin (op.plus_zero gx.2.1 p.origin)),?_⟩
    intro z
    have eq := p.pin z
    subst b
    exact nx (fun t l => p.origin t ((p.labels gx (p.row_zero (zero_axis p.origin)) t).mp l))
  exact ⟨f,a,⟨_,_,_,_,_,_,gx,p.incidence.mark p.origin,p.unit_right gx.1,
    p.times_zero_right gx.2.1,op.commute p.origin (op.plus_zero gx.1 p.origin)⟩,na⟩

/-- The effect of the inferred map on every ordered pair is
    exactly the response at x. No second shift is chosen. -/
theorem rf_factor (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) (mi : A x y e i) (mj : A x y f j)
    (form : Projective.form Q e true x y t) : Area Q e f i j t := by
  obtain ⟨h,xy,plus⟩ := form
  rcases ev_origin p x with ox|nx
  · have eq := p.pin ox
    subst x
    have zero := pair_unique p xy (origin_pair p y)
    subst h
    have op := Seed.moves p.incidence p.moves
    have one := op.single p.origin ((p.incidence.projective_plus p.moves _ _ _).mp plus)
      (op.plus_zero (.inl rfl) p.origin)
    subst t
    exact ((ev_path p).mp (ev_rows ((r.1 y e).2.1 p.origin mi)
      ((r.1 y f).2.1 p.origin mj))).area p ab (unit_area p)
  obtain ⟨k,z,base,nz⟩ := rf_witness p anc nx
  obtain ⟨u,mx⟩ := rf_take r x y x
  obtain ⟨v,mk⟩ := rf_take r x y k
  obtain ⟨_,_,xy',sx,ax⟩ := (deflect_iff p).mp (rf_force p anc r mx)
  obtain ⟨_,_,_,sk,ak⟩ := (deflect_iff p).mp (rf_force p anc r mk)
  have lift := area_shear_second p ab base ⟨_,_,sk,ak⟩
  have scale := add_scaled p sx ax (pair_unique p xy xy' ▸ plus)
  obtain ⟨_,s⟩ := p.product scale.1 (ev_factor p base)
  have a := area_scale_first p lift scale (ev_scaled_axis p s)
  obtain ⟨_,old⟩ := ev_total_area p ab i j
  obtain ⟨_,l⟩ := p.product (ev_factor p base) (ev_factor p old)
  have b := ev_area_map p ab (rf_map p anc r x y) mi mj old mx mk base l
  have eq := p.cancel_right nz (ab l) (area_single p a b ▸ s)
  exact eq ▸ old

theorem rf_readout (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) :
    ev_measure Q (A x y) e z ↔ Projective.form Q e true x y z := by
  obtain ⟨_,mi⟩ := rf_take r x y e
  obtain ⟨_,mj⟩ := rf_take r x y f
  apply (ev_measure_iff p ab (rf_map p anc r x y) mi mj).trans
  refine ⟨fun ar => ?_,rf_factor p anc ab r mi mj⟩
  obtain ⟨_,_,form,_⟩ := form_value p true x y
  exact area_single p (rf_factor p anc ab r mi mj form) ar ▸ form

#print axioms rf_witness
#print axioms rf_factor
#print axioms rf_readout
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
