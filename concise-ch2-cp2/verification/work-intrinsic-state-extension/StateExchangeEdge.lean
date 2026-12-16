import StateExchangeRelay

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


theorem se_case (h : se_setup K e i o D) (et : Links K e t) (pt : Partner K e t)
    (y : X) : Aligned L i y ∨ ∃ a, Partner K e a ∧ Links K y a := by
  obtain ⟨_,_,ax,_,_,_,_,_,high,ad,_⟩ := h
  obtain ⟨z,az,yz⟩ := ad y
  rcases ax z az with rfl|pz
  · exact .inl ((high _).mp (flip yz))
  obtain ⟨a,pa,za⟩ := lg_move et pt pz
  exact .inr ⟨a,pa,(total_on_line yz pa.aligned).mpr za⟩

theorem se_edge (h : se_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (et : Links K e t) (pt : Partner K e t)
    (tx : se_turn L D i x u) (ty : se_turn L D i y v) :
    Links K x y → Links K u v := by
  obtain ⟨_,_,_,_,c,ei,oo,low,high,_⟩ := id h
  rcases se_case h et pt y with ay|⟨d,pd,yd⟩
  · obtain ⟨r,ry⟩ := c.2.1 y
    have ar := four_aligned c.bridge.flip ei ry ay
    obtain ⟨⟨l,yl,lv⟩,w,vw,wy⟩ := ty
    have ev := c.bridge.flip.same ei ry vw (flip wy)
    have iv := link (flip ((low r).mpr ar)) (link (c.bridge.same ei oo yl
      ((high y).mpr ay)) lv)
    have rv := joint r v ev iv
    exact fun hit => links_swap ((rv u).mp ((se_track h (y:=u) (v:=x) ⟨tx.2,tx.1⟩ ry ar).mpr
      (links_swap hit)))
  obtain ⟨p,dp⟩ := c.1 d
  have nv : ¬ Origin L v := fun hv => hv p (links_swap
    ((se_track h ty dp pd.aligned).mp (links_swap yd)))
  obtain ⟨a,b,ab,aa,_,xb⟩ := se_vertical h x
  obtain ⟨z,az,zb⟩ := se_read h pd yd b
  obtain ⟨l,zl⟩ := c.1 z
  have la := se_relay h ty nv ab aa zl az zb
  obtain ⟨_,m,bx⟩ := se_slide h (flip xb)
  obtain ⟨w,zw⟩ := m.total z
  obtain ⟨j,wj⟩ := c.1 w
  have wx := (m.compare (fun hy => hy d yd) zw bx).mp zb
  have aw := (low w).mp (link ((low z).mpr az) (m.along zw))
  have ju := se_push h joint tx nv ab aa xb m bx zw zl wj la
  exact fun hit => (ju v (.inl rfl)).mp ((se_track h ty wj aw).mp
    ((wx y (.inl rfl)).mpr hit))

/-- The component exchange preserves the full family of linked probes. -/
theorem se_coupled (h : se_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (et : Links K e t) (pt : Partner K e t) :
    Coupled K (se_turn L D i) := by
  refine ⟨se_total h,?_,?_⟩
  · intro x
    obtain ⟨u,tx⟩ := se_total h x
    exact ⟨u,tx.2,tx.1⟩
  intro x y u v tx ty M N m
  obtain ⟨a,ya⟩ := m.1.1 y
  obtain ⟨b,vb⟩ := m.1.1 v
  have tab := se_follow h.2.2.2.2.1 m (se_live h) ty ya vb
  exact (m.probe_row ya (fun _ => Iff.rfl)).trans (Iff.trans
    ⟨se_edge h joint et pt tx tab,se_edge h joint et pt ⟨tx.2,tx.1⟩ ⟨tab.2,tab.1⟩⟩
    (m.probe_row vb (fun _ => Iff.rfl)).symm)

#print axioms se_case
#print axioms se_edge
#print axioms se_coupled
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
