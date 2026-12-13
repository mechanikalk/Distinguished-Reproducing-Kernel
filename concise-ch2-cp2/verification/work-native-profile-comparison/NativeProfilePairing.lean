import NativeProfileTables

/-! The table inclusion transports the whole Hermitian pairing. The
opposite unit is detected by the same finite term in both geometries.
This proves reflection of incidence even for a one-sided inclusion. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
variable {X Y Z : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {S : Z → Z → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y} {j k m : Z}
variable {t s : GaussianTerm}

open NativeIncidencePlane (Pairing)
open PencilMoves (product_axis)
variable {d : X}

theorem Covers.map_pair (g : Covers Q e f i R a b c) (h : Three Q e f i)
    (k : Three R a b c) (mx : Matches Q e f i x R a b c p)
    (my : Matches Q e f i y R a b c q) (pair : Pairing Q e f x y z)
    (link : Link Q e f i R a b c z l) : Pairing R a b p q l := by
  obtain ⟨_,moves,mirror,_,_⟩ := h.ground
  obtain ⟨_,moves',mirror',_,_⟩ := k.ground
  obtain ⟨u,v,u',v',gx,gp,tu,tv⟩ := mx
  obtain ⟨r,s,r',s',gy,gq,tr,ts⟩ := my
  obtain ⟨_,_,_,_,U,V,A,B,xx,yy,cr,cs,mul,mul',sum⟩ := pair
  obtain ⟨rfl,rfl⟩ := moves.point_labels mirror gx xx
  obtain ⟨rfl,rfl⟩ := moves.point_labels mirror gy yy
  have lu : Link Q e f i R a b c u u' := ⟨gx.1,gp.1,tu⟩
  have lv : Link Q e f i R a b c v v' := ⟨gx.2.1,gp.2.1,tv⟩
  have lr : Link Q e f i R a b c r r' := ⟨gy.1,gq.1,tr⟩
  have ls : Link Q e f i R a b c s s' := ⟨gy.2.1,gq.2.1,ts⟩
  obtain ⟨_,cr'⟩ := moves'.conjugate_exists mirror' gq.1
  obtain ⟨_,cs'⟩ := moves'.conjugate_exists mirror' gq.2.1
  obtain ⟨_,ma⟩ := g.total h A (product_axis mul)
  obtain ⟨_,mb⟩ := g.total h B (product_axis mul')
  have t := g.scalar h k
  exact ⟨_,_,_,_,_,_,_,_,gp,gq,cr',cs',t.times h k lu (lr.star h k cr cr') ma mul,
    t.times h k lv (ls.star h k cs cs') mb mul',t.plus h k ma mb link sum⟩

theorem Link.neg_unit (m : Link Q e f i R a b c x p) (h : Three Q e f i)
    (k : Three R a b c) : Opposite Q e f e x ↔ Opposite R a b a p := by
  have flip {D E : Type} {A : D → D → Prop} {B : E → E → Prop} {u v r z : D} {w j s t : E}
      (d : Link A u v r B w j s z t) (ha : Three A u v r) (hb : Three B w j s)
      (op : Opposite A u v u z) : Opposite B w j w t := by
    have draw := d.draw ha hb (t:=.neg .one) ⟨u,rfl,op⟩
    obtain ⟨y,eq,g⟩ := draw
    exact (show y=w from eq) ▸ g
  exact ⟨flip m h k,flip m.flip k h⟩

theorem Covers.incident (g : Covers Q e f i R a b c) (h : Three Q e f i)
    (k : Three R a b c) (mx : Matches Q e f i x R a b c p)
    (my : Matches Q e f i y R a b c q) : Q x y ↔ R p q := by
  obtain ⟨_,moves,mirror,proj,_⟩ := h.ground
  obtain ⟨z,pair⟩ := moves.pairing_exists mirror proj x y
  obtain ⟨_,link⟩ := g.total h z (PencilMoves.gram_axis pair)
  exact (h.edge_pairing pair).trans
    ((link.neg_unit h k).trans (k.edge_pairing (g.map_pair h k mx my pair link)).symm)

theorem Covers.point (g : Covers Q e f i R a b c) (h : Three Q e f i)
    (k : Three R a b c) (x : X) : ∃ p, Matches Q e f i x R a b c p := by
  obtain ⟨u,v,gx⟩ := h.ground.2.moves.grid.cover x
  obtain ⟨r,lu⟩ := g.total h u gx.1
  obtain ⟨s,lv⟩ := g.total h v gx.2.1
  obtain ⟨p,gp⟩ := k.ground.2.moves.make r s lu.2.1 lv.2.1
  exact ⟨p,u,v,r,s,gx,gp,lu.2.2,lv.2.2⟩

theorem Covers.clean (g : Covers Q e f i R a b c) (h : Three Q e f i)
    (k : Three R a b c) (clean : ∀ y, ¬ R y y) (x : X) : ¬ Q x x := by
  obtain ⟨p,m⟩ := g.point h k x
  exact fun hit => clean p ((g.incident h k m m).mp hit)

#print axioms Covers.map_pair
#print axioms Link.neg_unit
#print axioms Covers.incident
#print axioms Covers.point
#print axioms Covers.clean
end Concise.NativeIncidenceDiagram.LocalBook.Profile
