import ReturnUnitExteriorLagrange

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

namespace UnitExterior
variable {s : mg_side Q e f} {q r : X} {A B C F U V W : X × X × X}
variable {L M N R S T H J P : X × X}


/-- Read the two projection measurements on the constructed poles.
The first reading is the historical polar-line spread. -/
def polar (Q : X → X → Prop) (e f o : X) (s : mg_side Q e f) (A B C F : X × X × X) (q t : X) :=
  ∃ U V, pole Q e f s A B U ∧ pole Q e f s C F V ∧ mg_read Q e f o s U V q t

/-- The numerator is the exterior pairing times its adjoint. The denominator
is the product of the two Gram determinants, required to be nonzero. -/
def eta (Q : X → X → Prop) (e f : X) (s : mg_side Q e f) (A B C F : X × X × X) (t : X) :=
  ∃ u v a b d c, pairing Q e f s A B A B u ∧ pairing Q e f s C F C F v ∧
    pairing Q e f s A B C F a ∧ Adjoint Q e f a b ∧ Times Q e f u v d ∧
    ¬ Origin Q d ∧ Times Q e f a b c ∧ Times Q e f t d c

theorem polar_iff (p : Spine Q e f o) (l : pole Q e f s A B U) (r : pole Q e f s C F V) :
    polar Q e f o s A B C F q t ↔ mg_read Q e f o s U V q t := by
  refine ⟨?_,fun h => ⟨_,_,l,r,h⟩⟩
  rintro ⟨_,_,a',b',g⟩
  obtain rfl := pole_unique p l a'
  obtain rfl := pole_unique p r b'
  exact g

theorem exterior_modulus_eq_pole_modulus (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C) (hf : hg_vector Q e F)
    (l : pole Q e f s A B U) (r : pole Q e f s C F V)
    (uu : mg_form Q e f s U U u) (vv : mg_form Q e f s V V v)
    (uv : mg_form Q e f s U V a) (vu : mg_form Q e f s V U b)
    (den : Times Q e f u v d) (num : Times Q e f a b c) :
    eta Q e f s A B C F t ↔ ¬ Origin Q d ∧ Times Q e f t d c := by
  have x := (pole_norm p comm ha hb l).mp uu
  have y := (pole_norm p comm hc hf r).mp vv
  have z := (mixed_lagrange p comm hc hf ha hb r l).mp vu
  have star := mg_adj p vu uv
  refine ⟨?_,fun h => ⟨_,_,_,_,_,_,x,y,z,star,den,h.1,comm num,h.2⟩⟩
  rintro ⟨_,_,_,_,_,_,i,j,k,g,n,live,m',val⟩
  obtain rfl := pairing_unique p x i
  obtain rfl := pairing_unique p y j
  obtain rfl := pairing_unique p z k
  obtain rfl := adjoint_unique p star g
  obtain rfl := p.incidence.rays.single den n
  obtain rfl := p.incidence.rays.single (comm num) m'
  exact ⟨live,val⟩

theorem polarLineSpread_formula (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C) (hf : hg_vector Q e F) :
    polar Q e f o s A B C F q t ↔ eta Q e f s A B C F t ∧ Plus Q e f t q e := by
  obtain ⟨_,l,_⟩ := pole_value p s ha hb
  obtain ⟨_,r,_⟩ := pole_value p s hc hf
  have hu := pole_vector l
  have hv := pole_vector r
  obtain ⟨_,ru,uu⟩ := mg_value p s hu hu
  obtain ⟨_,rv,vv⟩ := mg_value p s hv hv
  obtain ⟨_,ra,uv⟩ := mg_value p s hu hv
  obtain ⟨_,rb,vu⟩ := mg_value p s hv hu
  obtain ⟨_,den⟩ := p.product ru rv
  obtain ⟨_,num⟩ := p.product ra rb
  have h := exterior_modulus_eq_pole_modulus p comm (t:=t) ha hb hc hf l r uu vv uv vu den num
  apply (polar_iff p l r).trans
  apply (mg_gram p comm hu hv uu vv uv vu den num).trans
  exact ⟨fun g => ⟨h.mpr ⟨g.1,g.2.2⟩,g.2.1⟩,fun g => ⟨(h.mp g.1).1,g.2,(h.mp g.1).2⟩⟩

theorem line_domain (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C) (hf : hg_vector Q e F)
    (x : pairing Q e f s A B A B u) (y : pairing Q e f s C F C F v) :
    (¬ Origin Q u ∧ ¬ Origin Q v) ↔ ∃ q t, polar Q e f o s A B C F q t ∧
      (∀ i j, polar Q e f o s A B C F i j → i=q ∧ j=t) ∧
      Plus Q e f q t e ∧ Adjoint Q e f q q ∧ Adjoint Q e f t t := by
  obtain ⟨_,l,_⟩ := pole_value p s ha hb
  obtain ⟨_,r,_⟩ := pole_value p s hc hf
  have h := mg_domain p comm (pole_vector l) (pole_vector r)
    ((pole_norm p comm ha hb l).mpr x) ((pole_norm p comm hc hf r).mpr y)
  constructor
  · intro live
    obtain ⟨_,_,g,one,add,a',b',_⟩ := h.mp live
    exact ⟨_,_,(polar_iff p l r).mpr g,fun _ _ m' => one _ _ ((polar_iff p l r).mp m'),add,a',b'⟩
  rintro ⟨_,_,g,_⟩
  obtain ⟨_,_,_,_,_,_,_,uu,vv,nu,nv,_⟩ := (polar_iff p l r).mp g
  exact ⟨pairing_unique p ((pole_norm p comm ha hb l).mp uu) x ▸ nu,
    pairing_unique p ((pole_norm p comm hc hf r).mp vv) y ▸ nv⟩

#print axioms polar
#print axioms eta
#print axioms polar_iff
#print axioms exterior_modulus_eq_pole_modulus
#print axioms polarLineSpread_formula
#print axioms line_domain

end UnitExterior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
