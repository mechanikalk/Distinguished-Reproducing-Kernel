import ReturnUnitExteriorRead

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


/-- A single row of (A',B')=(A,B)M, where R and S are the rows of M. -/
def apply_row (Q : X → X → Prop) (e f : X) (R S : X × X) (a b i j : X) :=
  ∃ L M, scale Q e f a R L ∧ scale Q e f b S M ∧ row_sum Q e f L M (i,j)

def transform (Q : X → X → Prop) (e f : X) (R S : X × X) (A B C F : X × X × X) :=
  apply_row Q e f R S A.1 B.1 C.1 F.1 ∧
  apply_row Q e f R S A.2.1 B.2.1 C.2.1 F.2.1 ∧
  apply_row Q e f R S A.2.2 B.2.2 C.2.2 F.2.2

theorem apply_value (p : Spine Q e f o) (r : row Q e R) (s' : row Q e S)
    (ha : Radial Q e a) (hb : Radial Q e b) : ∃ i j, apply_row Q e f R S a b i j := by
  obtain ⟨x,ax⟩ := p.product ha r.1
  obtain ⟨y,ay⟩ := p.product ha r.2
  obtain ⟨z,bz⟩ := p.product hb s'.1
  obtain ⟨w,bw⟩ := p.product hb s'.2
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,first⟩ := ops.sum_exists p.origin (product_axis ax) (product_axis bz)
  obtain ⟨_,second⟩ := ops.sum_exists p.origin (product_axis ay) (product_axis bw)
  exact ⟨_,_,(x,y),(z,w),⟨ax,ay⟩,⟨bz,bw⟩,first,second⟩

theorem change_value (p : Spine Q e f o) (r : row Q e R) (s' : row Q e S)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) :
    ∃ C F, transform Q e f R S A B C F := by
  obtain ⟨a,b,x⟩ := apply_value p r s' ha.1 hb.1
  obtain ⟨c,d,y⟩ := apply_value p r s' ha.2.1 hb.2.1
  obtain ⟨i,j,z⟩ := apply_value p r s' ha.2.2 hb.2.2
  exact ⟨(a,c,i),(b,d,j),x,y,z⟩

theorem change_minor (p : Spine Q e f o) (comm : Abelian Q e f)
    (x' : apply_row Q e f R S a b i j) (y' : apply_row Q e f R S c d k l)
    (rs : minor Q e f R S t) (h : minor Q e f (a,b) (c,d) u) (tu : Times Q e f t u v) :
    minor Q e f (i,j) (k,l) v := by
  obtain ⟨_,_,ax,bx,xh⟩ := x'
  obtain ⟨_,_,cy,dy,yh⟩ := y'
  exact two_blocks p comm ax cy bx dy xh yh
    (by
      obtain ⟨_,_,ad,bc,w⟩ := h
      exact ⟨_,_,ad,comm bc,w⟩)
    rs (comm tu)

theorem change_oriented (p : Spine Q e f o) (comm : Abelian Q e f)
    (x' : apply_row Q e f R S a b i j) (y' : apply_row Q e f R S c d k l)
    (rs : minor Q e f R S t) (h : oriented Q e f s (a,b) (c,d) u) (tu : Times Q e f t u v) :
    oriented Q e f s (i,j) (k,l) v := by
  obtain ⟨_,m,g⟩ := h
  obtain ⟨_,ti⟩ := p.product (product_axes tu).1 (minor_axis p m)
  obtain ⟨_,st⟩ := p.product (product_axes g).1 (product_axes tu).1
  exact ⟨_,change_minor p comm x' y' rs m ti,hg_chain p st ti (p.associate (comm st) g tu)⟩

theorem change_wedge (p : Spine Q e f o) (comm : Abelian Q e f)
    (g : transform Q e f R S A B C F) (rs : minor Q e f R S t)
    (h : wedge Q e f s A B U) (tu : hg_scale Q e f t U V) : wedge Q e f s C F V :=
  ⟨change_minor p comm g.2.1 g.2.2 rs h.1 tu.1,
    change_oriented p comm g.2.2 g.1 rs h.2.1 tu.2.1,
    change_oriented p comm g.1 g.2.1 rs h.2.2 tu.2.2⟩

/-- Changing the input pair scales its pole by the adjoint of the
determinant. This holds even for singular coefficient matrices. -/
theorem input_covariance (p : Spine Q e f o) (comm : Abelian Q e f)
    (g : transform Q e f R S A B C F) (rs : minor Q e f R S t)
    (h : pole Q e f s A B U) (tx : Adjoint Q e f t x) (xu : hg_scale Q e f x U V) :
    pole Q e f s C F V := by
  obtain ⟨W',w,m'⟩ := h
  have rw : hg_vector Q e W' := ⟨m'.1.radial,m'.2.1.radial,m'.2.2.radial⟩
  obtain ⟨_,tw,_⟩ := hg_scale_exists p (minor_axis p rs) rw
  exact ⟨_,change_wedge p comm g rs w tw,tx.product p m'.1 tw.1 (comm xu.1),
    tx.product p m'.2.1 tw.2.1 (comm xu.2.1),tx.product p m'.2.2 tw.2.2 (comm xu.2.2)⟩

theorem changed_pole (p : Spine Q e f o) (comm : Abelian Q e f)
    (g : transform Q e f R S A B C F) (rs : minor Q e f R S t)
    (h : pole Q e f s A B U) (nt : ¬ Origin Q t) :
    ∃ V x, pole Q e f s C F V ∧ hg_scale Q e f x U V ∧ ¬ Origin Q x := by
  obtain ⟨_,tx⟩ := adjoint_exists p (minor_axis p rs)
  obtain ⟨_,xu,_⟩ := hg_scale_exists p tx.1 (pole_vector h)
  exact ⟨_,_,input_covariance p comm g rs h tx xu,xu,tx.live p nt⟩

/-- The two independent two-by-two changes need only nonzero determinants.
The equivalence transports the non-null domain as well as the readings. -/
theorem polarLineSpread_basis_change (p : Spine Q e f o) (comm : Abelian Q e f)
    {A' B' C' F' : X × X × X}
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C) (hf : hg_vector Q e F)
    (g : transform Q e f R S A B A' B') (rs : minor Q e f R S a) (na : ¬ Origin Q a)
    (h : transform Q e f L M C F C' F') (lm : minor Q e f L M b) (nb : ¬ Origin Q b) :
    polar Q e f o s A B C F q t ↔ polar Q e f o s A' B' C' F' q t := by
  obtain ⟨_,l,_⟩ := pole_value p s ha hb
  obtain ⟨_,r,_⟩ := pole_value p s hc hf
  obtain ⟨_,_,l',ul,nu⟩ := changed_pole p comm g rs l na
  obtain ⟨_,_,r',vr,nv⟩ := changed_pole p comm h lm r nb
  exact (polar_iff p l r).trans ((mg_rescaling p comm ul vr nu nv).trans (polar_iff p l' r').symm)

#print axioms apply_row
#print axioms transform
#print axioms apply_value
#print axioms change_value
#print axioms change_minor
#print axioms change_oriented
#print axioms change_wedge
#print axioms input_covariance
#print axioms changed_pole
#print axioms polarLineSpread_basis_change

end UnitExterior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
