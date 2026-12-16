import ReturnCorDatum
import ReturnCentralMarked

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

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E F O : Y}
variable {C : Y → Y → Y → Prop} {A : Y → Y → Y → Y → Prop}

/-- Negating the column a second time reproduces the original incidence,
    including when a point has several names. -/
theorem pure_lift_neg (sym : ∀ x y, Q x y → Q y x)
    (pair : sc_pair Q (po_neg Q o) (po_neg Q o))
    (g : uc_base (ProbeHit Q (po_neg Q o)) e o N) :
    Equivalent Q (po_flip (ProbeHit Q (po_neg Q o)) o) := by
  intro x y
  constructor
  · intro h
    obtain ⟨z,n⟩ := pair.1.1 y
    exact ⟨z,(mi_sum sym pair).mpr n,(lm_undo sym pair g.1 n x).mpr h⟩
  rintro ⟨z,n,h⟩
  exact (lm_undo sym pair g.1 ((mi_sum sym pair).mp n) x).mp h

/-- Keep the original marks, both possible incidence readings and the
    uniqueness of the chart point belonging to each source name. -/
theorem pure_lift_chart (fr : ent_frame Q e o M) (ok : ent_datum Q) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      Start R E F O ∧ cor_roots R E F ∧ DistinctAxis Q e ∧ G e E ∧ G o O ∧
      (∀ {x a b}, G x a → G x b → a=b) ∧
      (Bridge Q R G ∨ Bridge Q (po_flip R O) G) := by
  obtain ⟨base,recur⟩ := ent_marked.mp fr
  obtain ⟨D,N,side,pair,g⟩ := ent_origin fr
  obtain ⟨Y,R,G,E,F,O,d,sep,dist,de,dz,p,anc⟩ := uc_plane g
  have proc := (zcn_transfer base recur pair g).mp ok
  have comm : Abelian R E F := uc_scalar proc d de dz sep p anc
  obtain ⟨_,_,z,_,neg,hit⟩ := anc
  have st : Start R E F O := ⟨weak_sketch_iff.mpr p,(commute_abelian p).mpr comm,
    (contact_iff p).mpr ⟨_,_,z,neg,hit⟩⟩
  refine ⟨Y,R,G,E,F,O,st,fun _ => uc_roots g d de dz sep p,?_,de,dz,
    fun a b => sep _ _ (d.same_row a b),?_⟩
  · exact fun r t => dist ((lm_twist_ray fr.1 pair).mpr r) ((lm_twist_row fr.1 pair).mpr t)
  rcases side with ⟨id,_⟩|⟨_,flip,_⟩
  · subst D
    exact .inl ⟨d.left,d.right,fun a b => (identity_probe _ _).symm.trans (d.edge a b)⟩
  subst D
  exact .inr ⟨d.left,d.right,fun a b =>
    (pure_lift_neg fr.1 pair g _ _).trans ((po_carry d dz).edge a b)⟩

/-- Read any chart table on names, without choosing representatives. -/
theorem pure_lift_table (single : ∀ {x a b}, G x a → G x b → a=b)
    (C : Y → Y → Y → Prop) : ∃ K, ir_carry G K C := by
  refine ⟨fun x y z => ∃ a b c, G x a ∧ G y b ∧ G z c ∧ C a b c,?_⟩
  intro x y z a b c u v w
  constructor
  · rintro ⟨i,j,k,h,l,m,r⟩
    exact single h u ▸ single l v ▸ single m w ▸ r
  exact fun r => ⟨a,b,c,u,v,w,r⟩

/-- The response cycle implements intrinsic negation on this same chart. -/
theorem pure_lift_cycle (st : Start R E F O) (r : rf_exact R A) :
    Equivalent (po_flip R O) (rf_other R A) := by
  have h := rf_rule_of st.1.spine st.from_contact (cx_ab st) r
  intro x y
  exact exists_congr fun _ => and_congr
    (rf_cycle_iff st.1.spine st.from_contact h).symm Iff.rfl

#print axioms pure_lift_neg
#print axioms pure_lift_chart
#print axioms pure_lift_table
#print axioms pure_lift_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
