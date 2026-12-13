import NativeHomogeneousDual

/-! A projection solves a row comparison. Composing the two directions acts by spread. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def RowProjection (Q : X → X → Prop) (e f o x y u v : X) :=
  ∃ m n w, RowFactor Q e f o x y m ∧ RowFactor Q e f o y y n ∧
    Radial Q e u ∧ Radial Q e v ∧ PointScale Q e o m u w ∧ PointScale Q e o n v w

def BackProjection (Q : X → X → Prop) (e f o x y u z : X) :=
  ∃ v, RowProjection Q e f o x y u v ∧ RowProjection Q e f o y x v z

theorem projection_eq (p : Spine Q e f o) (anc : Anchor Q e)
    (xy : Projective.form Q e true x y m) (yy : Projective.form Q e true y y n) :
    RowProjection Q e f o x y u v ↔ ∃ w, Times Q e f m u w ∧ Times Q e f n v w := by
  have row := row_factor p anc
  constructor
  · rintro ⟨_,_,w,r,k,ru,rv,mul,nul⟩
    obtain ⟨_,_,_,lu⟩ := form_value p true x y
    obtain ⟨_,_,_,lv⟩ := form_value p true y y
    obtain rfl := (lu _ ((row _ _ _).mp r)).trans (lu _ xy).symm
    obtain rfl := (lv _ ((row _ _ _).mp k)).trans (lv _ yy).symm
    exact ⟨w,scaled_value p ru ((point_scale p _ _ _).mp mul),
      scaled_value p rv ((point_scale p _ _ _).mp nul)⟩
  rintro ⟨w,mul,nul⟩
  exact ⟨m,n,w,(row _ _ _).mpr xy,(row _ _ _).mpr yy,(product_axes mul).2,(product_axes nul).2,
    ((motion_product p _ _ _).mpr mul).2,((motion_product p _ _ _).mpr nul).2⟩

theorem projection_value (p : Spine Q e f o) (a : Anchor Q e) (x y : X)
    (ru : Radial Q e u) : AxisValue Q e (RowProjection Q e f o x y u) := by
  obtain ⟨_,rm,xy,_⟩ := form_value p true x y
  obtain ⟨_,rn,yy,_⟩ := form_value p true y y
  obtain ⟨_,mu⟩ := p.product rm ru
  obtain ⟨_,rv,nv,only⟩ := p.divide_left rn (compact_live p a yy) (product_axis mu)
  refine ⟨_,rv,(projection_eq p a xy yy).mpr ⟨_,mu,nv⟩,?_⟩
  intro w g
  obtain ⟨_,r,t⟩ := (projection_eq p a xy yy).mp g
  exact only w (p.incidence.rays.single r mu ▸ t)

theorem back_value (p : Spine Q e f o) (a : Anchor Q e) (x y : X)
    (ru : Radial Q e u) : AxisValue Q e (BackProjection Q e f o x y u) := by
  obtain ⟨v,rv,l,lv⟩ := projection_value p a x y ru
  obtain ⟨z,rz,r,only⟩ := projection_value p a y x rv
  refine ⟨z,rz,⟨v,l,r⟩,?_⟩
  rintro w ⟨k,l',r'⟩
  exact only _ (lv k l' ▸ r')

theorem projection_scale (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (back : BackProjection Q e f o x y u z) (spread : ShearSpread Q e f o x y s) :
    Times Q e f u s z := by
  obtain ⟨_,rA,xx,_⟩ := form_value p true x x
  obtain ⟨_,rB,yy,_⟩ := form_value p true y y
  obtain ⟨_,rC,xy,_⟩ := form_value p true x y
  obtain ⟨_,rD,yx,_⟩ := form_value p true y x
  obtain ⟨_,den⟩ := p.product rA rB
  obtain ⟨_,cross⟩ := p.product rC rD
  obtain ⟨v,l,r⟩ := back
  obtain ⟨_,mu,nv⟩ := (projection_eq p a xy yy).mp l
  obtain ⟨_,dv,az⟩ := (projection_eq p a yx xx).mp r
  obtain ⟨_,g⟩ := (shear_spread p a c x y s).mp spread
  have su := ((measure_balance p a xx yy xy yx den cross).mp g).1
  obtain ⟨_,jD⟩ := p.product (product_axis mu) rD
  have uv := commute_reassociate p (c mu) cross jD
  have bk := commute_reassociate p nv (c dv) jD
  have zu := commute_reassociate p (c az) den (c bk)
  obtain ⟨_,us⟩ := p.product (product_axes mu).2 (product_axes su).1
  have live := p.product_nonzero (compact_live p a xx) (compact_live p a yy) den
  exact p.cancel_right live (p.associate us su uv) zu ▸ us

theorem back_projection (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (x y u z : X) :
    BackProjection Q e f o x y u z ↔ ∃ s, ShearSpread Q e f o x y s ∧ PanelMove Q e f o u s z e := by
  constructor
  · intro back
    obtain ⟨_,s,g,_⟩ := (spine_geometry p a).arithmetic.values x y
    have spread := (shear_spread p a c x y s).mpr ⟨_,g⟩
    exact ⟨s,spread,(panel_product p c).mpr (projection_scale p a c back spread)⟩
  rintro ⟨_,spread,panel⟩
  have mul := (panel_product p c).mp panel
  obtain ⟨_,_,back,_⟩ := back_value p a x y (product_axes mul).1
  exact p.incidence.rays.single (projection_scale p a c back spread) mul ▸ back

#print axioms RowProjection
#print axioms BackProjection
#print axioms projection_eq
#print axioms projection_value
#print axioms back_value
#print axioms projection_scale
#print axioms back_projection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
