import ReturnCorDatum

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

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}

/-- The compact response is the sum of the unit and the recovered pairing. -/
def pure_act_form (Q : X → X → Prop) (e x y z : X) :=
  ∃ a, Projective.pairing Q e x y a ∧ Projective.plus Q e e a z

theorem pure_act_form_value (p : Spine Q e f o) (x y : X) :
    ∃ a, pure_act_form Q e x y a := by
  obtain ⟨_,r,i,_⟩ := pair_value p x y
  obtain ⟨_,j⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) r
  exact ⟨_,_,i,(p.incidence.projective_plus p.moves _ _ _).mpr j⟩

theorem pure_act_factor (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) (mi : A x y e i) (mj : A x y f j)
    (form : pure_act_form Q e x y t) : Area Q e f i j t := by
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

theorem pure_act_readout (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) :
    ev_measure Q (A x y) e z ↔ pure_act_form Q e x y z := by
  obtain ⟨_,mi⟩ := rf_take r x y e
  obtain ⟨_,mj⟩ := rf_take r x y f
  apply (ev_measure_iff p ab (rf_map p anc r x y) mi mj).trans
  refine ⟨fun ar => ?_,pure_act_factor p anc ab r mi mj⟩
  obtain ⟨_,form⟩ := pure_act_form_value p x y
  exact area_single p (pure_act_factor p anc ab r mi mj form) ar ▸ form

theorem pure_act_contact_level (p : Spine Q e f o) (anc : Anchor Q e)
    (h : pure_act_form Q e x y a) : Q x y ↔ a = o := by
  obtain ⟨_,j,u⟩ := h
  have s := (p.incidence.projective_plus p.moves _ _ _).mp u
  refine (pair_hit p j).trans ((anchor_edge p.incidence p.moves anc j.1).trans ?_)
  exact ⟨fun ⟨_,g,k⟩ => (p.incidence.single p.moves s k).trans (p.pin g),
    fun eq => ⟨o,p.origin,eq ▸ s⟩⟩

theorem pure_contact (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) : Q x y ↔ rf_silent_image Q (A x y) := by
  have m := rf_map p anc r x y
  obtain ⟨d,_,val,_⟩ := ev_uniform p ab m
  have eq := pure_act_contact_level p anc ((pure_act_readout p anc ab r).mp val)
  apply eq.trans
  constructor
  · intro z w k u v mw mk
    subst d
    obtain ⟨_,d,de,act⟩ := val
    obtain ⟨_,dw⟩ := d.total w
    have sc := (ev_scale_iff p d de).mp (show ev_apply Q _ w _ from
      ⟨_,dw,fun _ => Iff.rfl⟩)
    have zero := pj_zero p p.origin sc
    exact ev_trans (act mw mk dw rfl) (rf_null Q (zero.symm ▸ p.origin) k w)
  intro silent
  have rep : rf_reproduce Q (A x y) e o := by
    intro k u v me mk
    exact ev_trans (rf_null Q p.origin k e) (ev_reverse (silent me mk))
  obtain ⟨_,_,_,uniq⟩ := ev_uniform p ab m
  exact (uniq _ val).trans (uniq _ ((rf_unit p anc ab m).mp rep)).symm

theorem pure_exact (s : Start Q e f o) : rf_exact Q (Deflect Q e) := by
  have p := s.1.spine
  have r := rf_example p s.from_contact
  exact ⟨r.1,r.2.2,fun _ _ => (pure_contact p s.from_contact (cx_ab s) r).mp⟩

theorem pure_flip (s : Start Q e f o) (r : rf_exact Q A) :
    Equivalent (rf_other Q A) (po_other Q) := by
  have p := s.1.spine
  have r := rf_rule_of p s.from_contact (cx_ab s) r
  intro x y
  constructor
  · rintro ⟨t,c,hit⟩
    exact ⟨o,p.origin,t,(rf_cycle_iff p s.from_contact r).mp c,hit⟩
  rintro ⟨j,z,t,h,hit⟩
  have eq := p.pin z
  subst j
  exact ⟨t,(rf_cycle_iff p s.from_contact r).mpr h,hit⟩

#print axioms pure_act_form
#print axioms pure_act_form_value
#print axioms pure_act_factor
#print axioms pure_act_readout
#print axioms pure_act_contact_level
#print axioms pure_contact
#print axioms pure_exact
#print axioms pure_flip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
