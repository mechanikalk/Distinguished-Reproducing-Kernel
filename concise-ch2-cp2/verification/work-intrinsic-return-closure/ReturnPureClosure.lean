import ReturnPureRestriction
import ReturnPureLaw
import ReturnCorChart
import ReturnIntersectionSolution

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
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
open NativeIncidencePlane (Corner)
variable {α β γ : Subtype (idc_core Q e f o)}

theorem pure_corner (h : rf_law Q e o) (s : Start Q e f o)
    (r : Corner (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ α) :
    Corner Q e f α.val := by
  have p := s.1.spine
  exact ⟨(pure_same h s (α:=⟨e,idc_unit Q e f o⟩) p.unit).mp r.1,
    (pure_same h s (α:=⟨f,ix_upright s⟩) p.upright).mp r.2⟩

theorem pure_grid (h : rf_law Q e o) (s : Start Q e f o)
    (g : Grid (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ α β γ) :
    Grid Q e f α.val β.val γ.val := by
  have p := s.1.spine
  obtain ⟨a,b,l,d,w,k,r,m,n⟩ := g
  exact ⟨(pure_radial h s).mp a,(pure_radial h s).mp b,
    (pure_same h s (α:=⟨e,idc_unit Q e f o⟩) p.unit).mp l,d.val,w.val,
    pure_corner h s k,(pure_radial h s).mp r,
    (pure_same h s (α:=⟨e,idc_unit Q e f o⟩) p.unit).mp m,
    (pure_same h s (α:=⟨f,ix_upright s⟩) p.upright).mp n⟩

theorem pure_plus (h : rf_law Q e o) (s : Start Q e f o) :
    Plus (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ α β γ ↔
      Plus Q e f α.val β.val γ.val := by
  have p := s.1.spine
  have q := pure_spine h s
  have push {z} (t : Plus (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩
      ⟨f,ix_upright s⟩ α β z) : Plus Q e f α.val β.val z.val := by
    obtain ⟨r,x,d,g,k,l⟩ := t
    have c := pure_corner h s k
    exact ⟨(pure_radial h s).mp r,x.val,d.val,pure_grid h s g,c,
      (pure_same h s (α:=d) (p.diagonal c).1).mp l⟩
  refine ⟨push,?_⟩
  intro t
  have r := (p.incidence.projective_plus p.moves _ _ _).mpr t
  obtain ⟨z,w⟩ := (Seed.moves q.incidence q.moves).sum_exists q.origin
    (ix_down (x:=⟨e,idc_unit Q e f o⟩) (y:=α) r.1) (ix_down (y:=β) r.2.1)
  exact (Subtype.ext (p.incidence.single p.moves (push w) t) : z=γ) ▸ w

theorem pure_times (h : rf_law Q e o) (s : Start Q e f o) :
    Times (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ α β γ ↔
      Times Q e f α.val β.val γ.val := by
  have p := s.1.spine
  have q := pure_spine h s
  have push {z} (t : Times (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩
      ⟨f,ix_upright s⟩ α β z) : Times Q e f α.val β.val z.val := by
    obtain ⟨x,y,g,j,r⟩ := t
    exact ⟨x.val,y.val,pure_grid h s g,pure_grid h s j,(pure_radial h s).mp r⟩
  refine ⟨push,?_⟩
  intro t
  have r := product_axes t
  obtain ⟨z,w⟩ := q.product (ix_down (y:=α) r.1) (ix_down (y:=β) r.2)
  exact (Subtype.ext (p.incidence.rays.single (push w) t) : z=γ) ▸ w

theorem pure_start (h : rf_law Q e o) (s : Start Q e f o) :
    Start (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ ⟨o,ix_origin s⟩ := by
  have p := s.1.spine
  have q := pure_spine h s
  refine ⟨weak_sketch_iff.mpr q,(commute_abelian q).mpr (fun t => (pure_times h s).mpr
    (cx_ab s ((pure_times h s).mp t))),(contact_iff q).mpr ?_⟩
  obtain ⟨_,a,_,ra,_,k⟩ := s.from_contact
  have neg := (gp_grid_contact s ra).mp (p.symmetric k)
  let b : Subtype (idc_core Q e f o) := ⟨a,(idc_closed Q e f o).2.2.1 (idc_unit Q e f o) neg⟩
  have ne := (pure_plus h s (α:=⟨e,idc_unit Q e f o⟩) (β:=b) (γ:=⟨o,ix_origin s⟩)).mpr neg
  exact ⟨_,b,q.origin,((q.incidence.projective_plus q.moves _ _ _).mpr
    ((Seed.moves q.incidence q.moves).commute q.origin ne)).2.2.2,k⟩

theorem pure_grid_iff (h : rf_law Q e o) (s : Start Q e f o) :
    Grid (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ α β γ ↔
    Grid Q e f α.val β.val γ.val := by
  refine ⟨pure_grid h s,?_⟩
  intro g
  have p := s.1.spine
  obtain ⟨a,b,l⟩ := (pure_spine h s).cover γ
  obtain ⟨i,j⟩ := p.incidence.coords p.moves (pure_grid h s l) g (fun _ => Iff.rfl)
  exact (Subtype.ext i : a=α) ▸ (Subtype.ext j : b=β) ▸ l

theorem pure_star (h : rf_law Q e o) (s : Start Q e f o) :
    Adjoint (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ α β ↔
      Adjoint Q e f α.val β.val := by
  have q := pure_spine h s
  have push {b} (t : Adjoint (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩
      ⟨f,ix_upright s⟩ α b) : Adjoint Q e f α.val b.val := by
    obtain ⟨r,k,g,j⟩ := t
    have nk : ¬ Origin Q k.val := by
      intro z
      have v := pure_grid h s g
      exact s.1.spine.live (link (fun i _ => ⟨fun l => (s.1.spine.origin _ l).elim,
        fun l => (z i l).elim⟩) (flip v.2.2.1))
    exact ⟨(pure_radial h s).mp r,k.val,pure_grid h s g,(pure_same h s nk).mp j⟩
  refine ⟨push,?_⟩
  intro t
  obtain ⟨b,w⟩ := adjoint_exists q (ix_down (y:=α) t.radial)
  exact (Subtype.ext (adjoint_unique s.1.spine (push w) t) : b=β) ▸ w

theorem pure_comparison (h : rf_law Q e o) (s : Start Q e f o) :
    gp_axis (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩
      Q e f (ix_axis Q e f o) := by
  refine ⟨⟨?_,fun x r => ⟨x.val,rfl,(pure_radial h s).mp r⟩,fun _ t => t,?_,?_⟩,
    fun t => t.2,?_,⟨rfl,.inl rfl⟩,fun a b => a.1.symm.trans b.1,
    fun a b => Subtype.ext (a.1.trans b.1.symm)⟩
  · rintro a _ ⟨rfl,r⟩
    exact ⟨ix_down r,a,rfl,r⟩
  · rintro _ _ _ _ _ _ ⟨rfl,_⟩ ⟨rfl,_⟩ ⟨rfl,_⟩
    exact pure_plus h s
  · rintro _ _ _ _ _ _ ⟨rfl,_⟩ ⟨rfl,_⟩ ⟨rfl,_⟩
    exact pure_times h s
  rintro _ _ _ _ ⟨rfl,_⟩ ⟨rfl,_⟩
  exact pure_star h s

/-- The construction is idempotent at its induced marks. -/
theorem pure_again (h : rf_law Q e o) (s : Start Q e f o) (x : Subtype (idc_core Q e f o)) :
    idc_core (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ ⟨o,ix_origin s⟩ x := by
  intro W w
  have cl := idc_closed Q e f o
  let V := fun a => ∃ u : idc_core Q e f o a, W ⟨a,u⟩
  suffices v : gp_closed Q e f o V from (x.property V v).elim (fun _ b => b)
  refine ⟨⟨_,w.1⟩,?_,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ ⟨a,A⟩ ⟨b,B⟩ t
    exact ⟨cl.2.1 a b t,w.2.1 A B ((pure_plus h s).mpr t)⟩
  · rintro _ _ ⟨a,A⟩ t
    exact ⟨cl.2.2.1 a t,w.2.2.1 A ((pure_plus h s).mpr t)⟩
  · rintro _ _ _ ⟨a,A⟩ ⟨b,B⟩ t
    exact ⟨cl.2.2.2.1 a b t,w.2.2.2.1 A B ((pure_times h s).mpr t)⟩
  · rintro _ _ ⟨a,A⟩ t
    exact ⟨cl.2.2.2.2.1 a t,w.2.2.2.2.1 A ((pure_times h s).mpr t)⟩
  · rintro _ _ ⟨a,A⟩ t
    exact ⟨cl.2.2.2.2.2.1 a t,w.2.2.2.2.2.1 A ((pure_times h s).mpr t)⟩
  rintro _ _ _ ⟨a,A⟩ ⟨b,B⟩ t
  exact ⟨cl.2.2.2.2.2.2 a b t,w.2.2.2.2.2.2 A B ((pure_grid_iff h s).mpr t)⟩

/-- The roots needed by the return law are already in the intersection. -/
theorem pure_core_roots (h : rf_law Q e o) (s : Start Q e f o) :
    cor_roots (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨f,ix_upright s⟩ := by
  intro x rx
  obtain ⟨b,m⟩ := cor_full h s x.val ((pure_radial h s).mp rx)
  exact ⟨⟨b,(idc_closed Q e f o).2.2.2.2.2.1 x.property m⟩,(pure_times h s).mpr m⟩

theorem pure_core_law (h : rf_law Q e o) (s : Start Q e f o) :
    rf_law (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ ⟨o,ix_origin s⟩ :=
  pure_law (pure_start h s) (pure_core_roots h s)

theorem pure_core_datum (h : rf_law Q e o) (s : Start Q e f o) :
    Concise.ContactInput.datum (idc_rel Q (idc_core Q e f o)) :=
  pure_datum (pure_start h s) (pure_core_roots h s)

/-- Both the extracted chart and its generated restriction obey the literal
    sentence. The second intersection contains every point of the first
    with its induced marks. The axial operations are carried by inclusion. -/
theorem pure_return (a : Concise.ContactInput.datum Q) :
    ∃ (Y : Type) (R : Y → Y → Prop) (E F O : Y) (s : Start R E F O),
      cor_chart Q R E F O ∧ Concise.ContactInput.datum R ∧ rf_law R E O ∧
      Concise.ContactInput.datum (idc_rel R (idc_core R E F O)) ∧
      rf_law (idc_rel R (idc_core R E F O)) ⟨E,idc_unit R E F O⟩ ⟨O,ix_origin s⟩ ∧
      gp_axis (idc_rel R (idc_core R E F O)) ⟨E,idc_unit R E F O⟩ ⟨F,ix_upright s⟩
        R E F (ix_axis R E F O) ∧
      ∀ x, idc_core (idc_rel R (idc_core R E F O)) ⟨E,idc_unit R E F O⟩
        ⟨F,ix_upright s⟩ ⟨O,ix_origin s⟩ x := by
  obtain ⟨Y,R,E,F,O,g⟩ := cor_present a
  have h := pure_law g.1 g.2.1
  exact ⟨Y,R,E,F,O,g.1,g,pure_datum g.1 g.2.1,h,pure_core_datum h g.1,
    pure_core_law h g.1,pure_comparison h g.1,pure_again h g.1⟩

#print axioms pure_corner
#print axioms pure_grid
#print axioms pure_plus
#print axioms pure_times
#print axioms pure_start
#print axioms pure_grid_iff
#print axioms pure_star
#print axioms pure_comparison
#print axioms pure_again
#print axioms pure_core_roots
#print axioms pure_core_law
#print axioms pure_core_datum
#print axioms pure_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
