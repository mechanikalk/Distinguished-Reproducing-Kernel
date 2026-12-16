import ReturnReflexRead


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

/-- An incidence leaves no comparison distinguishable from the diagonal.
    All transformed pairs are tested. No input is singled out. -/
def rf_silent_image (Q M : X → X → Prop) :=
  ∀ {w k u v}, M w u → M k v → ev_link Q u v w w

def rf_exact (Q : X → X → Prop) (A : X → X → X → X → Prop) :=
  (∀ y w, rf_axis Q (fun x u => A x y w u) w) ∧
  (∀ {x y w k u v}, A x y w u → A y x k v → Q w v → Q u k) ∧
  ∀ x y, Q x y → rf_silent_image Q (A x y)

theorem rf_null (Q : X → X → Prop) (ho : Origin Q o) (k w : X) :
    ev_link Q o k w w := by
  apply ev_trans _ (ev_flat Q k w)
  intro U h
  refine h.1 o k k ?_
  intro i q t rt
  exact ⟨fun hit => (ho _ hit).elim,fun hit => (q _ rt hit).elim⟩

/-- Test the image of x against all stationary probes by carrying
    those probes through the same change. -/
theorem rf_stationary (p : Spine Q e f o) (ab : Abelian Q e f)
    (axis : ∀ y w, rf_axis Q (fun i v => A i y w v) w)
    (mx : A x y x u) (mk : A x y k v) : ev_link Q u k u v := by
  obtain ⟨_,ra,ax⟩ := rf_affine p (axis y x)
  obtain ⟨_,sx,add⟩ := ax mx
  obtain ⟨_,plus⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) ra
  have su := add_scaled p sx add ((p.incidence.projective_plus p.moves _ _ _).mpr plus)
  obtain ⟨_,base⟩ := ev_total_area p ab x k
  have other := area_shear_second p ab base
    ((ev_column p).mp (rf_offset p (axis y k) mk))
  obtain ⟨_,prod⟩ := p.product su.1 (ev_factor p base)
  have sz := ev_scaled_axis p prod
  exact (ev_area p ab (area_scale_first p base su sz)
    (area_scale_first p other su sz)).mpr rfl

theorem rf_vanish (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (axis : ∀ y w, rf_axis Q (fun i v => A i y w v) w)
    (silent : rf_silent_image Q (A x y)) (mx : A x y x u) : Origin Q u := by
  have row : SameRow Q u o := by
    apply rf_separate p anc ab
    intro k
    obtain ⟨_,mk⟩ := (axis y k).1 x
    exact ev_trans (rf_stationary p ab axis mx mk)
      (ev_trans (silent mx mk) (ev_reverse (rf_null Q p.origin k x)))
  exact fun k h => p.origin k ((row k).mp h)

theorem rf_rule_of (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (h : rf_exact Q A) : rf_rule Q A := by
  refine ⟨h.1,?_,h.2.1⟩
  intro x y hit
  obtain ⟨u,m⟩ := (h.1 y x).1 x
  exact ⟨u,m,rf_vanish p anc ab h.1 (h.2.2 x y hit) m⟩

theorem rf_contact (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) : Q x y ↔ rf_silent_image Q (A x y) := by
  have m := rf_map p anc r x y
  obtain ⟨d,_,val,_⟩ := ev_uniform p ab m
  have eq := contact_level p anc ((rf_readout p anc ab r).mp val)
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

theorem rf_exact_iff (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f) :
    rf_exact Q A ↔ rf_rule Q A :=
  ⟨rf_rule_of p anc ab,fun r => ⟨r.1,r.2.2,fun _ _ => (rf_contact p anc ab r).mp⟩⟩

#print axioms rf_silent_image
#print axioms rf_exact
#print axioms rf_null
#print axioms rf_stationary
#print axioms rf_vanish
#print axioms rf_rule_of
#print axioms rf_contact
#print axioms rf_exact_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
