import ReturnGrowTurnBase

/-! Exchange the two readings using the one coupled motion. Incidence transports provide the directions used in the slide argument. -/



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

theorem gr_incline (h : gr_setup K e i o D) (pa : Partner K e a) (ya : Links K y a) :
    ∃ w, Same L y o w ∧ ¬ Same L i o w := by
  obtain ⟨ho,_,ax,rot,_,_,_,low,high,_⟩ := id h
  obtain ⟨r,⟨U,c,yr⟩,ar⟩ := rot y
  obtain ⟨w,wi⟩ := c.2.1 i
  obtain ⟨_,ov⟩ := c.1 o
  have oo : U o o := gr_pin h (((Transport.links c).origin ov).mp ho) ▸ ov
  have pr := (ax r ar).resolve_left (fun eq => ((Transport.links c).origin yr).mpr (eq.symm ▸ ho) a ya)
  have yw := (Transport.links c).flip.same yr oo wi ((cm_partner_same pr o i).mpr
    ((high i).mpr ⟨i,.inl rfl,fun _ => Iff.rfl⟩))
  refine ⟨w,yw,?_⟩
  intro zero
  have pw := (ax _ ((low _).mp zero)).resolve_left (fun eq =>
    gr_live h (((Transport.links c).origin wi).mp (eq.symm ▸ ho)))
  obtain ⟨M,N,m,wa⟩ := pair_then (pair_back pw) pa
  obtain ⟨t,ty⟩ := m.2.1.2.1 y
  have yt : Aligned L y t := (show Partner K y t from pair_back ⟨_,_,m.swap,ty⟩).aligned
  exact ho _ ((total_on_line yw yt).mpr ((m.link wa ty).mpr (links_swap ya)))

theorem gr_level (h : gr_setup K e i o D) (pa : Partner K e a) (ya : Links K y a)
    (b : X) (ab : Aligned L i b) : ∃ w, Same L y o w ∧ Same L i w b := by
  obtain ⟨ho,_,_,_,_,_,_,_,_,_⟩ := id h
  have ni := gr_live h
  obtain ⟨w,yw,nw⟩ := gr_incline h pa ya
  obtain ⟨_,z,_,_,az,wz⟩ := gr_vertical h w
  have nz : ¬ Origin L z := by
    intro hz
    have zz := gr_pin h hz
    subst z
    exact nw (flip wz)
  rcases gr_pair h ni az with ez|⟨A,B,l,p,il,lz⟩
  · exact (nz (ez.symm ▸ ho)).elim
  rcases gr_pair h ni ab with eb|⟨C,R,t,q,it,tb⟩
  · subst b
    exact ⟨o,ident,ident⟩
  have m := linked_join (linked_reverse p) q
  have lt : Chain (Reverse A) C l t := ⟨i,il,it⟩
  obtain ⟨v,wv⟩ := m.1.1 w
  have oo := m.fixes ho (fun hz => gr_pin h hz)
  exact ⟨v,(m.parallel.compare (fun hy => hy a ya) oo wv).mp yw,
    link ((m.parallel.compare ni wv lt).mp (link wz (fun r _ => (lz r).symm)))
      (fun r _ => tb r)⟩

theorem gr_read (h : gr_setup K e i o D) (pa : Partner K e a) (ya : Links K y a)
    (x : X) : ∃ z, Aligned L e z ∧ Same L y z x := by
  obtain ⟨_,_,_,_,_,_,_,low,_⟩ := id h
  obtain ⟨_,b,_,_,ab,xb⟩ := gr_vertical h x
  obtain ⟨w,yw,wb⟩ := gr_level h pa ya b ab
  obtain ⟨_,m,wx⟩ := gr_slide h (link wb (flip xb))
  obtain ⟨z,oz⟩ := m.total o
  exact ⟨z,(low z).mp (m.along oz),(m.compare (fun hy => hy a ya) oz wx).mp yw⟩

theorem gr_track (h : gr_setup K e i o D) (ty : se_turn L D i y v)
    (ab : D a b) (aa : Aligned L e a) : Links K a y ↔ Links K b v := by
  obtain ⟨_,_,_,_,c,ei,_⟩ := h
  obtain ⟨w,yw,wv⟩ := ty.1
  have eq := total_on_line wv (four_aligned c.bridge ei ab aa)
  exact (c.bridge.edge ab yw).trans
    ⟨fun hit => links_swap (eq.mp (links_swap hit)),fun hit => links_swap (eq.mpr (links_swap hit))⟩

theorem gr_relay (h : gr_setup K e i o D) (ty : se_turn L D i y v)
    (nv : ¬ Origin L v) (ab : D a b) (aa : Aligned L e a)
    (zt : D z t) (az : Aligned L e z) (zb : Same L y z b) : Same L v t a := by
  apply gr_probes h nv
  intro M N l m vl
  obtain ⟨r,yr⟩ := m.1.1 y
  have tr := se_follow h.2.2.2.2.1 m (gr_live h) ty yr vl
  exact (gr_track h tr zt az).symm.trans
    ((total_on_line zb (m.1.aligned yr)).trans
      (gr_track h (y:=l) (v:=r) ⟨tr.2,tr.1⟩ ab aa).symm)

theorem gr_push (h : gr_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (tx : se_turn L D i x u) (nv : ¬ Origin L v)
    (ab : D a b) (aa : Aligned L e a) (xb : Same L i x b)
    (m : Slide L i M) (bx : M b x) (zw : M z w)
    (zt : D z t) (wj : D w j) (ta : Same L v t a) : Same L v j u := by
  have ni := gr_live h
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

theorem gr_case (h : gr_setup K e i o D) (et : Links K e t) (pt : Partner K e t)
    (y : X) : Aligned L i y ∨ ∃ a, Partner K e a ∧ Links K y a := by
  obtain ⟨_,_,ax,_,_,_,_,_,high,ad,_⟩ := h
  obtain ⟨z,az,yz⟩ := ad y
  rcases ax z az with rfl|pz
  · exact .inl ((high _).mp (flip yz))
  obtain ⟨a,pa,za⟩ := lg_move et pt pz
  exact .inr ⟨a,pa,(total_on_line yz pa.aligned).mpr za⟩

theorem gr_edge (h : gr_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (et : Links K e t) (pt : Partner K e t)
    (tx : se_turn L D i x u) (ty : se_turn L D i y v) :
    Links K x y → Links K u v := by
  obtain ⟨_,_,_,_,c,ei,oo,low,high,_⟩ := id h
  rcases gr_case h et pt y with ay|⟨d,pd,yd⟩
  · obtain ⟨r,ry⟩ := c.2.1 y
    have ar := four_aligned c.bridge.flip ei ry ay
    obtain ⟨⟨l,yl,lv⟩,w,vw,wy⟩ := ty
    have ev := c.bridge.flip.same ei ry vw (flip wy)
    have iv := link (flip ((low r).mpr ar)) (link (c.bridge.same ei oo yl
      ((high y).mpr ay)) lv)
    have rv := joint r v ev iv
    exact fun hit => links_swap ((rv u).mp ((gr_track h (y:=u) (v:=x) ⟨tx.2,tx.1⟩ ry ar).mpr
      (links_swap hit)))
  obtain ⟨p,dp⟩ := c.1 d
  have nv : ¬ Origin L v := fun hv => hv p (links_swap
    ((gr_track h ty dp pd.aligned).mp (links_swap yd)))
  obtain ⟨a,b,ab,aa,_,xb⟩ := gr_vertical h x
  obtain ⟨z,az,zb⟩ := gr_read h pd yd b
  obtain ⟨l,zl⟩ := c.1 z
  have la := gr_relay h ty nv ab aa zl az zb
  obtain ⟨_,m,bx⟩ := gr_slide h (flip xb)
  obtain ⟨w,zw⟩ := m.total z
  obtain ⟨j,wj⟩ := c.1 w
  have wx := (m.compare (fun hy => hy d yd) zw bx).mp zb
  have aw := (low w).mp (link ((low z).mpr az) (m.along zw))
  have ju := gr_push h joint tx nv ab aa xb m bx zw zl wj la
  exact fun hit => (ju v (.inl rfl)).mp ((gr_track h ty wj aw).mp
    ((wx y (.inl rfl)).mpr hit))

theorem gr_coupled (h : gr_setup K e i o D)
    (joint : ∀ x y, Same L e x y → Same L i x y → SameRow L x y)
    (et : Links K e t) (pt : Partner K e t) :
    Coupled K (se_turn L D i) := by
  refine ⟨gr_total h,?_,?_⟩
  · intro x
    obtain ⟨u,tx⟩ := gr_total h x
    exact ⟨u,tx.2,tx.1⟩
  intro x y u v tx ty M N m
  obtain ⟨a,ya⟩ := m.1.1 y
  obtain ⟨b,vb⟩ := m.1.1 v
  have tab := se_follow h.2.2.2.2.1 m (gr_live h) ty ya vb
  exact (m.probe_row ya (fun _ => Iff.rfl)).trans (Iff.trans
    ⟨gr_edge h joint et pt tx tab,gr_edge h joint et pt ⟨tx.2,tx.1⟩ ⟨tab.2,tab.1⟩⟩
    (m.probe_row vb (fun _ => Iff.rfl)).symm)

theorem gr_swap (h : gr_setup K e i o D) :
    se_turn L D i e i ∧ se_turn L D i i e ∧
    ∀ a, Partner K e a → ¬ Links K i a := by
  obtain ⟨ho,_,_,_,c,ei,oo,low,high,_⟩ := h
  obtain ⟨j,ij⟩ := c.1 i
  have oi := (high i).mpr ⟨i,.inl rfl,fun _ => Iff.rfl⟩
  have je := link (flip (c.bridge.same ei oo ij oi)) ((low e).mpr
    ⟨e,.inl rfl,fun _ => Iff.rfl⟩)
  have z : se_turn L D i e i := ⟨⟨i,ei,ident⟩,j,ij,je⟩
  exact ⟨z,⟨z.2,z.1⟩,fun a pa ia => ho a ((total_on_line oi pa.aligned).mpr ia)⟩

#print axioms gr_incline
#print axioms gr_level
#print axioms gr_read
#print axioms gr_track
#print axioms gr_relay
#print axioms gr_push
#print axioms gr_case
#print axioms gr_edge
#print axioms gr_coupled
#print axioms gr_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
