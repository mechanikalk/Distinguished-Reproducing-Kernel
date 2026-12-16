import ReturnCorDual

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
/-- If the two presented planes are entirely generated, the point
    relation already covers both carriers. Repeated labels are allowed. -/
theorem cor_all (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (l : ∀ x, idc_core Q e f o x) (r : ∀ y, idc_core R E F O y) :
    ∃ G, Bridge Q R G ∧ G e E := by
  obtain ⟨a,_,pa,_⟩ := cor_exact h s k t
  obtain ⟨left,right,u,edge,_⟩ := cor_axes_graph h s k t pa.1
  exact ⟨_,⟨fun x => (left x).mp (l x),fun y => (right y).mp (r y),@edge⟩,u⟩

/-- Compare generated solutions on the compact face, independently
    of the incidence face with which either input was supplied. -/
theorem cor_solutions (h : rf_solution Q e K L) (k : rf_solution R E C D')
    (l : ∀ (Z : Type) (P : Z → Z → Prop) (i j z : Z), cx_frame K e P i j z →
      ∀ x, idc_core P i j z x)
    (r : ∀ (Z : Type) (P : Z → Z → Prop) (i j z : Z), cx_frame C E P i j z →
      ∀ x, idc_core P i j z x) :
    ∃ G, Bridge (Links K) (Links C) G ∧ G e E ∧ ir_carry G K C ∧ ir_carry G L D' := by
  obtain ⟨Z,P,i,j,z,a⟩ := cx_source h
  obtain ⟨V,S,u,v,w,b⟩ := cx_source k
  obtain ⟨_,m,unit⟩ := cor_all a.1 a.2.1 b.1 b.2.1 (l _ _ _ _ _ a) (r _ _ _ _ _ b)
  obtain ⟨_,d,ei⟩ := a.2.2
  obtain ⟨_,g,eu⟩ := b.2.2
  have both := idc_across (idc_across d.flip m).flip g.flip
  have carry := tn_across (rf_again h).1 (rf_again k).1 both
  exact ⟨_,both,⟨u,⟨i,ei,unit⟩,eu⟩,carry.1.mpr ⟨u,⟨i,ei,unit⟩,eu⟩,
    carry.2.mpr ⟨u,⟨i,ei,unit⟩,eu⟩⟩

/-- Compare the generated restrictions on the original labels. The same
    relation preserves both tables, including the output label. -/
theorem cor_inside {a : U e} {b : V E}
    (h : idc_inside Q e K L U a) (k : idc_inside R E C D' V b) :
    ∃ G, Bridge (idc_rel (Links K) U) (idc_rel (Links C) V) G ∧
      G ⟨e,a⟩ ⟨E,b⟩ ∧ ir_carry G (idc_table K U) (idc_table C V) ∧
      ir_carry G (idc_table L U) (idc_table D' V) := by
  obtain ⟨_,d,u,i,j⟩ := cor_solutions h.1 k.1 h.2.2.2.2 k.2.2.2.2
  exact ⟨_,⟨d.left,d.right,fun l r =>
    (h.2.1 _ _).trans ((d.edge l r).trans (k.2.1 _ _).symm)⟩,u,i,j⟩

/-- The common generated part of arbitrary inputs, with no reference
    field, third plane, coverage premise or given correspondence. -/
theorem cor_return (h : Concise.ContactInput.datum Q) (k : Concise.ContactInput.datum R) :
    ∃ (e : X) (K L : X → X → X → Prop) (U : X → Prop) (a : U e)
      (E : Y) (C D : Y → Y → Y → Prop) (V : Y → Prop) (b : V E),
      rf_solution Q e K L ∧ rf_solution R E C D ∧
      idc_inside Q e K L U a ∧ idc_inside R E C D V b ∧
      Concise.ContactInput.datum (idc_rel Q U) ∧ Concise.ContactInput.datum (idc_rel R V) ∧
      ∃ G, Bridge (idc_rel (Links K) U) (idc_rel (Links C) V) G ∧
        G ⟨e,a⟩ ⟨E,b⟩ ∧ ir_carry G (idc_table K U) (idc_table C V) ∧
        ir_carry G (idc_table L U) (idc_table D V) := by
  obtain ⟨e,K,L,U,a,i,p,x,_⟩ := ix_return h
  obtain ⟨E,C,D,V,b,j,q,y,_⟩ := ix_return k
  exact ⟨e,K,L,U,a,E,C,D,V,b,i,j,p,q,x,y,cor_inside p q⟩

#print axioms cor_all
#print axioms cor_solutions
#print axioms cor_inside
#print axioms cor_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
