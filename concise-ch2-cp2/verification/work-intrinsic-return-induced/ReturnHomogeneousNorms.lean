import ReturnHomogeneousProjection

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


/-- Mixed projection and discarded norm formulas on all homogeneous vectors.
Only the equations of incidence and displacement enter the argument. -/
theorem hg_norms (p : Spine Q e f o)
    (ha : hg_vector Q e A) (hu : hg_vector Q e U) (hw : hg_vector Q e W)
    (xx : hg_form Q e f s A A u) (yx : hg_form Q e f s B A b)
    (proj : hg_project Q e f o s A B U W k)
    (uw : hg_form Q e f s U W o) (wu : hg_form Q e f s W U o) :
    ∃ m r, hg_form Q e f s W W m ∧ hg_form Q e f s U U r ∧
      hg_form Q e f s A W m ∧ hg_form Q e f s W A m ∧
      hg_form Q e f s A U r ∧ hg_form Q e f s U A r ∧
      Times Q e f k b m ∧ Plus Q e f m r u ∧ Adjoint Q e f m m ∧ Adjoint Q e f r r := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨m,rm,ww⟩ := hg_value p s hw hw
  obtain ⟨r,rr,uu⟩ := hg_value p s hu hu
  have fm := hg_adj p ww ww
  have fr := hg_adj p uu uu
  have aw := hg_add_left p ww uw proj.2.2 (ops.plus_zero rm p.origin)
  have au := hg_add_left p wu uu proj.2.2 (ops.commute p.origin (ops.plus_zero rr p.origin))
  have wa := hg_reflect p ha hw aw fm
  have ua := hg_reflect p ha hu au fr
  obtain ⟨_,_,xy⟩ := hg_value p s ha (B:=B)
    ⟨(product_axes proj.2.1.1).2,(product_axes proj.2.1.2.1).2,(product_axes proj.2.1.2.2).2⟩
  obtain ⟨z,kb⟩ := p.product (product_axes proj.2.1.1).1 (hg_adj p xy yx).1
  have eq := hg_unique p (hg_mul_left p yx proj.2.1 kb) wa
  obtain ⟨d,mr⟩ := ops.sum_exists p.origin rm rr
  have du := hg_unique p (hg_add_left p wa ua proj.2.2 mr) xx
  exact ⟨m,r,ww,uu,aw,wa,au,ua,eq ▸ kb,du ▸ mr,fm,fr⟩

theorem hg_split (p : Spine Q e f o) (ha : hg_vector Q e A) (hb : hg_vector Q e B)
    (xx : hg_form Q e f s A A u) (yy : hg_form Q e f s B B v)
    (xy : hg_form Q e f s A B a) (yx : hg_form Q e f s B A b)
    (nv : ¬ Origin Q v) :
    ∃ U W k m r, hg_project Q e f o s A B U W k ∧
      (∀ C V j, hg_project Q e f o s A B C V j → C=U ∧ V=W ∧ j=k) ∧
      hg_vector Q e U ∧ hg_vector Q e W ∧
      hg_form Q e f s U W o ∧ hg_form Q e f s W U o ∧
      hg_form Q e f s W W m ∧ hg_form Q e f s U U r ∧
      hg_form Q e f s A W m ∧ hg_form Q e f s W A m ∧
      hg_form Q e f s A U r ∧ hg_form Q e f s U A r ∧
      Times Q e f k v a ∧ Times Q e f k b m ∧ Plus Q e f m r u ∧
      Adjoint Q e f m m ∧ Adjoint Q e f r r := by
  obtain ⟨U,W,k,proj,hu,hw,kv,one⟩ := hg_projection p ha hb xy yy nv
  obtain ⟨uw,wu⟩ := hg_orthogonal p hb hu hw proj
  obtain ⟨m,r,ww,uu,aw,wa,au,ua,kb,mr,fm,fr⟩ := hg_norms p ha hu hw xx yx proj uw wu
  exact ⟨U,W,k,m,r,proj,one,hu,hw,uw,wu,ww,uu,aw,wa,au,ua,kv,kb,mr,fm,fr⟩

#print axioms hg_norms
#print axioms hg_split

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
