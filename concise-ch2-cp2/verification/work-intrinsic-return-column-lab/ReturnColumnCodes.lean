import ReturnOneRecovery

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

/-- A presentation with no two names for a row. -/
def col_model (Q : X → X → Prop) :=
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop),
    Bridge Q R G ∧ ∀ u v, SameRow R u v → u=v

/-- Only a relational encoding is required.  The type may contain unused codes. -/
def col_codes (E : X → X → Prop) :=
  ∃ (Y : Type) (G : X → Y → Prop), (∀ x, ∃ y, G x y) ∧
    ∀ {x y a b}, G x a → G y b → (E x y ↔ a=b)

/-- Equality of outgoing rows must also preserve all incoming edges. -/
def col_columns (Q : X → X → Prop) :=
  ∀ {x y}, SameRow Q x y → ∀ z, Q z x ↔ Q z y

theorem col_sym (sy : ∀ x y, Q x y → Q y x) : col_columns Q :=
  fun {x y} r z => ⟨fun g => sy y z ((r z).mp (sy z x g)),
    fun g => sy x z ((r z).mpr (sy z y g))⟩

theorem col_read {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
    (d : Bridge Q R G) (sep : ∀ p q, SameRow R p q → p=q)
    {p q : Y} (xp : G x p) (yq : G y q) : SameRow Q x y ↔ p=q := by
  apply (ir_push_row d xp yq).trans
  exact ⟨sep p q, fun h => by subst q; exact fun _ => Iff.rfl⟩

theorem col_model_iff : col_model Q ↔ col_columns Q ∧ col_codes (SameRow Q) := by
  constructor
  · rintro ⟨Y,R,G,d,sep⟩
    refine ⟨?_,Y,G,d.left,fun xp yq => col_read d sep xp yq⟩
    intro x y r z
    obtain ⟨p,xp⟩ := d.left x
    obtain ⟨q,yq⟩ := d.left y
    obtain ⟨t,zt⟩ := d.left z
    have h := (col_read d sep xp yq).mp r
    subst q
    exact (d.edge zt xp).trans (d.edge zt yq).symm
  rintro ⟨columns,Y,G,tot,read⟩
  let Z := Subtype (fun p : Y => ∃ x, G x p)
  let L := fun (x : X) (p : Z) => G x p.val
  let R := fun (p q : Z) => ∃ x y, L x p ∧ L y q ∧ Q x y
  have d : Bridge Q R L := by
    refine ⟨?_,fun p => p.property,?_⟩
    · intro x
      obtain ⟨p,xp⟩ := tot x
      exact ⟨⟨p,x,xp⟩,xp⟩
    intro x y p q xp yq
    refine ⟨fun xy => ⟨x,y,xp,yq,xy⟩,?_⟩
    rintro ⟨a,b,ap,bq,ab⟩
    have ra : SameRow Q a x := (read ap xp).mpr rfl
    have rb : SameRow Q b y := (read bq yq).mpr rfl
    exact (columns rb x).mp ((ra b).mp ab)
  refine ⟨Z,R,L,d,?_⟩
  intro p q r
  obtain ⟨x,xp⟩ := d.right p
  obtain ⟨y,yq⟩ := d.right q
  exact Subtype.ext ((read xp yq).mp ((ir_push_row d xp yq).mpr r))

theorem col_model_sym (sy : ∀ x y, Q x y → Q y x) :
    col_model Q ↔ col_codes (SameRow Q) :=
  col_model_iff.trans ⟨And.right,fun c => ⟨col_sym sy,c⟩⟩

theorem col_asymmetric : ¬ col_model (fun (_ : Prop) (p : Prop) => p) := by
  intro m
  have inc := (col_model_iff.mp m).1 (x:=True) (y:=False) (fun _ => Iff.rfl) True
  exact inc.mp True.intro

theorem col_compose {Y Z : Type} {R : Y → Y → Prop} {T : Z → Z → Prop}
    {G : X → Y → Prop} {H : Y → Z → Prop} (d : Bridge Q R G) (g : Bridge R T H) :
    Bridge Q T (fun x z => ∃ y, G x y ∧ H y z) := by
  constructor
  · intro x
    obtain ⟨y,u⟩ := d.left x
    obtain ⟨z,v⟩ := g.left y
    exact ⟨z,y,u,v⟩
  · intro z
    obtain ⟨y,v⟩ := g.right z
    obtain ⟨x,u⟩ := d.right y
    exact ⟨x,y,u,v⟩
  rintro x y p q ⟨a,xa,ap⟩ ⟨b,yb,bq⟩
  exact (d.edge xa yb).trans (g.edge ap bq)

theorem col_bridge {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
    (d : Bridge Q R G) : col_model Q ↔ col_model R := by
  constructor
  · rintro ⟨Z,T,H,g,sep⟩
    exact ⟨Z,T,_,col_compose d.flip g,sep⟩
  rintro ⟨Z,T,H,g,sep⟩
  exact ⟨Z,T,_,col_compose d g,sep⟩

/-- The chart supplies codes for the original names even when the chart
was constructed on the opposite polarity. -/
theorem col_frame {M : X → X → Prop} (fr : ent_frame Q e o M) : col_model Q := by
  obtain ⟨D,N,_,pair,g⟩ := ent_origin fr
  obtain ⟨Y,R,G,E,F,O,d,sep,_,_,_,_,_⟩ := uc_plane g
  refine (col_model_sym fr.1).mpr ⟨Y,G,d.left,?_⟩
  intro x y p q xp yq
  exact (lm_twist_row fr.1 pair).symm.trans (col_read d sep xp yq)

theorem col_datum (h : Concise.ContactInput.datum Q) : col_model Q := by
  obtain ⟨e,o,M,fr,_⟩ := sgl_iff.mp (sgl_literal.mp h)
  exact col_frame fr

theorem col_phase (h : Concise.ContactInput.phase Q) : col_model Q :=
  col_datum (op_prior.mp h)

#print axioms col_model
#print axioms col_codes
#print axioms col_columns
#print axioms col_sym
#print axioms col_read
#print axioms col_model_iff
#print axioms col_model_sym
#print axioms col_asymmetric
#print axioms col_compose
#print axioms col_bridge
#print axioms col_frame
#print axioms col_datum
#print axioms col_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
