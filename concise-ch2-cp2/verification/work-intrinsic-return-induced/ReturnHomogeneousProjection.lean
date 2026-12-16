import ReturnHomogeneousForm
import ReturnHomogeneousVector

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

open HistoricalGram
variable {s : Bool} {q r : X} {A B C U V W : X × X × X}


/-- A projection is an incident vector reached along the supplied pole.
No formula for the coefficient is included. The dropped component is W. -/
def hg_project (Q : X → X → Prop) (e f o : X) (s : Bool)
    (A B U W : X × X × X) (k : X) :=
  hg_form Q e f s U B o ∧ hg_scale Q e f k B W ∧ hg_plus Q e f W U A

theorem hg_projection (p : Spine Q e f o) (ha : hg_vector Q e A) (hb : hg_vector Q e B)
    (xy : hg_form Q e f s A B a) (yy : hg_form Q e f s B B v)
    (nv : ¬ Origin Q v) :
    ∃ U W k, hg_project Q e f o s A B U W k ∧
      hg_vector Q e U ∧ hg_vector Q e W ∧ Times Q e f k v a ∧
      ∀ C V j, hg_project Q e f o s A B C V j → C=U ∧ V=W ∧ j=k := by
  have ops := Seed.moves p.incidence p.moves
  have rv := (hg_adj p yy yy).1
  obtain ⟨_,_,yx⟩ := hg_value p s hb ha
  obtain ⟨k,rk,kv,one⟩ := p.divide_right rv nv (hg_adj p xy yx).radial
  obtain ⟨W,sc,hw⟩ := hg_scale_exists p rk hb
  obtain ⟨U,add,hu⟩ := hg_solve p hw ha
  have wy := hg_mul_left p yy sc kv
  obtain ⟨r,rr,uy⟩ := hg_value p s hu hb
  obtain ⟨_,ar⟩ := ops.sum_exists p.origin (product_axis kv) rr
  obtain rfl := hg_unique p (hg_add_left p wy uy add ar) xy
  have eq := ops.cancel p.origin ar (ops.plus_zero (product_axis kv) p.origin)
  refine ⟨U,W,k,⟨eq ▸ uy,sc,add⟩,hu,hw,kv,?_⟩
  rintro C V j ⟨cb,sh,vca⟩
  obtain ⟨z,jv⟩ := p.product (product_axes sh.1).1 rv
  have zy := hg_mul_left p yy sh jv
  have za := hg_unique p (hg_add_left p zy cb vca (ops.plus_zero (product_axis jv) p.origin)) xy
  have jk := one j (za ▸ jv)
  subst j
  have vw := hg_scale_unique p sh sc
  subst V
  exact ⟨hg_cancel p vca add,rfl,rfl⟩

theorem hg_reflect (p : Spine Q e f o) (ha : hg_vector Q e A) (hb : hg_vector Q e B)
    (xy : hg_form Q e f s A B a) (ab : Adjoint Q e f a b) :
    hg_form Q e f s B A b := by
  obtain ⟨_,_,yx⟩ := hg_value p s hb ha
  exact adjoint_unique p (hg_adj p xy yx) ab ▸ yx

theorem hg_orthogonal (p : Spine Q e f o) (hb : hg_vector Q e B)
    (hu : hg_vector Q e U) (hw : hg_vector Q e W)
    (proj : hg_project Q e f o s A B U W k) :
    hg_form Q e f s U W o ∧ hg_form Q e f s W U o := by
  have bu := hg_reflect p hu hb proj.1 (adjoint_zero p)
  have wu := hg_mul_left p bu proj.2.1 (p.times_zero_right (product_axes proj.2.1.1).1)
  exact ⟨hg_reflect p hw hu wu (adjoint_zero p),wu⟩

#print axioms hg_project
#print axioms hg_projection
#print axioms hg_reflect
#print axioms hg_orthogonal

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
