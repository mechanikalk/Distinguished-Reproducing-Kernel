import ReturnUnitGeometry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 30000000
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
variable {s : mg_side Q e f} {q r : X} {A B C U V W : X × X × X}

/-- Evaluate a recovered pairing with an involutory multiplier and the
    recovered unit. No sign parameter is supplied by the user. -/
def mg_affine (Q : X → X → Prop) (e f : X) (s : mg_side Q e f) (x y u : X) :=
  ∃ n, Projective.pairing Q e x y n ∧ mg_sign Q e f s e n u

theorem mg_affine_value (p : Spine Q e f o) (s : mg_side Q e f) (x y : X) :
    ∃ u, Radial Q e u ∧ mg_affine Q e f s x y u := by
  obtain ⟨n,r,l,_⟩ := pair_value p x y
  obtain ⟨_,ru,v⟩ := mg_sign_value p s (.inl rfl) r
  exact ⟨_,ru,n,l,v⟩

theorem mg_affine_unique (p : Spine Q e f o)
    (l : mg_affine Q e f s x y a) (r : mg_affine Q e f s x y b) : a=b := by
  obtain ⟨_,m,h⟩ := l
  obtain ⟨_,n,g⟩ := r
  obtain rfl := pair_unique p m n
  exact mg_sign_unique p h g

theorem mg_lift (p : Spine Q e f o) (g : Grid Q e f a b x) (h : Grid Q e f c d y) :
    mg_form Q e f s (e,a,b) (e,c,d) u ↔ mg_affine Q e f s x y u := by
  have first : hg_slot Q e f e e e := ⟨e,adjoint_unit p,p.unit_left (.inl rfl)⟩
  have read : ∀ v, mg_form Q e f s (e,a,b) (e,c,d) v → mg_affine Q e f s x y v := by
    rintro v ⟨w,_,_,_,t,⟨_,ca,ma⟩,⟨_,cb,mb⟩,add,ans⟩
    have wt : w=e := hg_slot_unique p t first
    subst w
    exact ⟨_,pair_grid p g h ca cb ma mb add,ans⟩
  refine ⟨read u,fun m => ?_⟩
  have va : hg_vector Q e (e,a,b) := ⟨.inl rfl,g.1,g.2.1⟩
  have vb : hg_vector Q e (e,c,d) := ⟨.inl rfl,h.1,h.2.1⟩
  obtain ⟨_,_,val⟩ := mg_value p s va vb
  exact mg_affine_unique p (read _ val) m ▸ val

/-- The compact cubic table is the cube of the affine form. -/
theorem mg_first (st : Start Q e f o) (side : s.val = e) :
    rf_value Q (Deflect Q e) e x y z ↔
    ∃ a b, mg_affine Q e f s x y a ∧ Times Q e f a a b ∧ Times Q e f a b z := by
  have p := st.1.spine
  refine (pure_act_formula st).trans ⟨?_,?_⟩
  · rintro ⟨n,a,b,t,u,v,w⟩
    exact ⟨a,b,⟨n,t,(mg_pos p side).mpr u⟩,v,w⟩
  rintro ⟨a,b,⟨n,t,u⟩,v,w⟩
  exact ⟨n,a,b,t,(mg_pos p side).mp u,v,w⟩

/-- The partner is the total reciprocal of the other cube. -/
theorem mg_second (st : Start Q e f o) (side : Plus Q e f e s.val o) :
    rf_partner Q (Deflect Q e) e x y z ↔
    ∃ a b c, mg_affine Q e f s x y a ∧ Times Q e f a a b ∧ Times Q e f a b c ∧
      NativeIncidencePlane.Reciprocal Q e f c z := by
  have p := st.1.spine
  refine (pure_act_partner_formula st).trans ⟨?_,?_⟩
  · rintro ⟨n,a,b,c,t,u,v,w,l⟩
    exact ⟨a,b,c,⟨n,t,(mg_neg p side).mpr u⟩,v,w,l⟩
  rintro ⟨a,b,c,⟨n,t,u⟩,v,w,l⟩
  exact ⟨n,a,b,c,t,(mg_neg p side).mp u,v,w,l⟩

/-- The two readings as fractions with their common denominator cleared. -/
def mg_measure (Q : X → X → Prop) (e f : X) (s : mg_side Q e f) (x y q t : X) :=
  ∃ u v a b d c, mg_affine Q e f s x x u ∧ mg_affine Q e f s y y v ∧
    mg_affine Q e f s x y a ∧ mg_affine Q e f s y x b ∧
    Times Q e f u v d ∧ Times Q e f a b c ∧ ¬ Origin Q d ∧
    Plus Q e f t q e ∧ Times Q e f t d c

theorem mg_formula (p : Spine Q e f o) (xx : mg_affine Q e f s x x u)
    (yy : mg_affine Q e f s y y v) (xy : mg_affine Q e f s x y a)
    (yx : mg_affine Q e f s y x b) (uv : Times Q e f u v d) (ab : Times Q e f a b c) :
    mg_measure Q e f s x y q t ↔ ¬ Origin Q d ∧ Plus Q e f t q e ∧ Times Q e f t d c := by
  refine ⟨?_, fun h => ⟨u,v,a,b,d,c,xx,yy,xy,yx,uv,ab,h⟩⟩
  rintro ⟨_,_,_,_,_,_,l,m,n,i,j,k,r⟩
  obtain rfl := mg_affine_unique p l xx
  obtain rfl := mg_affine_unique p m yy
  obtain rfl := mg_affine_unique p n xy
  obtain rfl := mg_affine_unique p i yx
  obtain rfl := p.incidence.rays.single j uv
  obtain rfl := p.incidence.rays.single k ab
  exact r

/-- The fractional readings are exactly the normalized components of the
    orthogonal decomposition. This includes the null boundary. -/
theorem mg_metric (st : Start Q e f o) (g : Grid Q e f a b x) (h : Grid Q e f c d y) :
    mg_measure Q e f s x y q t ↔ mg_read Q e f o s (e,a,b) (e,c,d) q t := by
  have p := st.1.spine
  have va : hg_vector Q e (e,a,b) := ⟨.inl rfl,g.1,g.2.1⟩
  have vb : hg_vector Q e (e,c,d) := ⟨.inl rfl,h.1,h.2.1⟩
  obtain ⟨_,ru,xx⟩ := mg_affine_value p s x x
  obtain ⟨_,rv,yy⟩ := mg_affine_value p s y y
  obtain ⟨_,ri,xy⟩ := mg_affine_value p s x y
  obtain ⟨_,rj,yx⟩ := mg_affine_value p s y x
  obtain ⟨_,uv⟩ := p.product ru rv
  obtain ⟨_,ij⟩ := p.product ri rj
  exact (mg_formula p xx yy xy yx uv ij).trans (mg_gram p (cx_ab st) va vb
    ((mg_lift p g g).mpr xx) ((mg_lift p h h).mpr yy)
    ((mg_lift p g h).mpr xy) ((mg_lift p h g).mpr yx) uv ij).symm

#print axioms mg_affine
#print axioms mg_affine_value
#print axioms mg_affine_unique
#print axioms mg_lift
#print axioms mg_first
#print axioms mg_second
#print axioms mg_measure
#print axioms mg_formula
#print axioms mg_metric
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
