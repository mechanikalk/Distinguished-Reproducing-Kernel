import StateExchangeRail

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


local notation "L" => Links K


theorem se_track (h : se_setup K e i o D) (ty : se_turn L D i y v)
    (ab : D a b) (aa : Aligned L e a) : Links K a y ↔ Links K b v := by
  obtain ⟨_,_,_,_,c,ei,_⟩ := h
  obtain ⟨w,yw,wv⟩ := ty.1
  have eq := total_on_line wv (four_aligned c.bridge ei ab aa)
  exact (c.bridge.edge ab yw).trans
    ⟨fun hit => links_swap (eq.mp (links_swap hit)),fun hit => links_swap (eq.mpr (links_swap hit))⟩

/-- Equivalent readings of perpendicular components remain equivalent
    after exchanging them. Test every scaled copy of the probe. -/
theorem se_relay (h : se_setup K e i o D) (ty : se_turn L D i y v)
    (nv : ¬ Origin L v) (ab : D a b) (aa : Aligned L e a)
    (zt : D z t) (az : Aligned L e z) (zb : Same L y z b) : Same L v t a := by
  apply se_probes h nv
  intro M N l m vl
  obtain ⟨r,yr⟩ := m.1.1 y
  have tr := se_follow h.2.2.2.2.1 m (se_live h) ty yr vl
  exact (se_track h tr zt az).symm.trans
    ((total_on_line zb (m.1.aligned yr)).trans
      (se_track h (y:=l) (v:=r) ⟨tr.2,tr.1⟩ ab aa).symm)

/-- Applying a horizontal slide before the forward transformation
    has exactly the two readings of the transposed slide. -/
theorem se_push (h : se_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (tx : se_turn L D i x u) (nv : ¬ Origin L v)
    (ab : D a b) (aa : Aligned L e a) (xb : Same L i x b)
    (m : Slide L i M) (bx : M b x) (zw : M z w)
    (zt : D z t) (wj : D w j) (ta : Same L v t a) : Same L v j u := by
  have ni := se_live h
  obtain ⟨ho,ne,ax,_,c,ei,oo,low,high,_⟩ := h
  obtain ⟨⟨dx,xd,du⟩,dy,ud,dyx⟩ := tx
  obtain ⟨r,ra⟩ := c.2.1 a
  obtain ⟨s,rs⟩ := m.total r
  obtain ⟨p,sp⟩ := c.1 s
  obtain ⟨q,qu⟩ := c.2.1 u
  have br : Same L e b r := link (flip ((high b).mpr (four_aligned c.bridge ei ab aa)))
    (c.bridge.flip.same ei oo ra ((low a).mpr aa))
  have es := (m.compare ne bx rs).mp br
  have eq := c.bridge.flip.same ei xd qu du
  have aq : Same L e a u := c.bridge.flip.same ei ab ud (link (flip xb) (flip dyx))
  have isq : Same L i s q := by
    obtain ⟨l,il⟩ := c.1 i
    have al : Aligned L e l := (low _).mp (c.bridge.same ei oo il ((high _).mpr ⟨i,.inl rfl,fun _ => Iff.rfl⟩))
    have pl := (ax _ al).resolve_left (fun eq => ni ((c.bridge.origin il).mpr (eq.symm ▸ ho)))
    exact link (flip (m.along rs)) (c.bridge.flip.same il ra qu ((cm_partner_same pl _ _).mpr aq))
  have sq := joint s q (link (flip es) eq) isq
  have pu : SameRow L p u := by
    intro k
    obtain ⟨_,lk⟩ := c.2.1 k
    exact (c.bridge.edge sp lk).symm.trans ((sq _).trans (c.bridge.edge qu lk))
  have jp := ((via_bridge c.bridge.flip m.toParallel).compare nv
    ⟨z,w,zt,zw,wj⟩ ⟨r,s,ra,rs,sp⟩).mp ta
  exact link jp (fun k _ => pu k)

#print axioms se_track
#print axioms se_relay
#print axioms se_push
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
