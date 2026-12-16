import LocalReflection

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


/-- Only patches centered at neighbors of e are inspected. -/
def lr_first (K : X → X → X → Prop) (e f : X) :=
  ∀ x z, Links K e x → Links K x z →
    ∃ y w, ReflectsAt K e f x y ∧ ReflectsAt K e f z w ∧ Links K y w

theorem lr_first_hit (et : Links K e t) (loc : lr_first K e f) :
    ∃ y, Links K y f := by
  obtain ⟨y,_,ty,_⟩ := loc t e et (links_swap et)
  exact ⟨y,(mark_test ty).1.mp (links_swap et)⟩

/-- The actual slide from o to e makes the f line silent at e. -/
theorem lr_cross (ho : Origin (Links K) o) (s : Productive K e f o)
    (ay : Aligned (Links K) f y) : ¬ Links K e y := by
  obtain ⟨_,m,oe⟩ := s.slides
  exact fun ey => ho y ((total_on_line (m.along oe) ay).mpr ey)

/-- All partners of e have the same silence. Move the second point
    back along the opposite leg and use preservation of alignment. -/
theorem lr_cross_all (ho : Origin (Links K) o) (s : Productive K e f o)
    (ay : Aligned (Links K) f y) (px : Partner K e x) : ¬ Links K y x := by
  obtain ⟨M,N,m,ex⟩ := px
  obtain ⟨v,vy⟩ := m.2.1.2.1 y
  exact fun yx => lr_cross ho s ((m.2.1.2.2 vy f).mpr ay) ((m.link ex vy).mpr (links_swap yx))

theorem lr_read (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (p : SymmetryPairing K e x e a) : Same (Links K) e x a := by
  intro u ru
  rcases cov u ⟨_,ru,fun _ => Iff.rfl⟩ with eq|⟨M,N,m,eu⟩
  · subst u
    exact ⟨fun hit => (ho x (links_swap hit)).elim,fun hit => (ho a (links_swap hit)).elim⟩
  exact p.2 _ _ _ _ m eu eu

/-- Pull the address of a rotated point back to the f line. When
    all tests on the first line vanish, the two readings agree and
    the original point lies on the f line. -/
theorem lr_other (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (s : Productive K e f o) (et : Links K e t)
    (c : Coupled K D) (fu : D f u) (pu : Partner K e u)
    (quiet : ∀ a, Partner K e a → ¬ Links K x a) : Aligned (Links K) f x := by
  have path : PathEquation K e f o (JointStop K e f o) := g
  obtain ⟨v,xv⟩ := c.1 x
  obtain ⟨a,p⟩ := contact_addresses path et v
  obtain ⟨w,wa⟩ := c.2.1 a
  obtain ⟨M,N,m,eu⟩ := pu
  have au := total_on_axis (linked_reverse m) (show Reverse M u e from eu)
    (show Aligned (Links K) e a from ⟨_,p.1,fun _ => Iff.rfl⟩)
  have aw := four_aligned c.bridge.flip fu wa au
  have side : Same (Links K) e x w := by
    intro i ri
    rcases cov i ⟨_,ri,fun _ => Iff.rfl⟩ with eq|pi
    · subst i
      exact ⟨fun hit => (ho x (links_swap hit)).elim,fun hit => (ho w (links_swap hit)).elim⟩
    exact ⟨fun hit => (quiet i pi hit).elim,fun hit => (lr_cross_all ho s aw pi hit).elim⟩
  have other : Same (Links K) f x w := by
    intro i ri
    obtain ⟨j,ij⟩ := c.1 i
    have aj := total_on_axis m eu (four_aligned c.bridge fu ij ⟨_,ri,fun _ => Iff.rfl⟩)
    exact (c.bridge.edge xv ij).trans ((total_on_line (lr_read ho cov p) aj).trans
      (c.bridge.edge wa ij).symm)
  obtain ⟨b,rb,row⟩ := aw
  exact ⟨b,rb,fun i => (row i).trans (g.joint side other i).symm⟩

/-- One observed edge pins the reflected mark. Its image and f
    share a neighbor on the f line and thus have the same row. -/
theorem lr_pin (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (s : Productive K e f o) (et : Links K e t)
    (c : Coupled K D) (fu : D f u) (pu : Partner K e u)
    (loc : lr_first K e f) : ReflectsAt K e f e f := by
  obtain ⟨y,b,ty,eb,yb⟩ := loc t e et (links_swap et)
  have fy := links_swap ((mark_test ty).1.mp (links_swap et))
  have quiet (a : X) (pa : Partner K e a) : ¬ Links K b a := by
    obtain ⟨M,N,m,ea⟩ := pa
    obtain ⟨v,fv⟩ := m.1.1 f
    exact fun ba => lr_cross ho s (m.1.aligned fv) ((eb M N a v m ea fv).2.mp ba)
  obtain ⟨d,rd,row⟩ := lr_other ho cov g s et c fu pu quiet
  have eq := rd.resolve_right (fun no => no ⟨y,fy,(row y).mpr (links_swap yb)⟩)
  subst d
  intro M N a v m ea fv
  exact ⟨(eb _ _ _ _ m ea fv).1.trans (row v).symm,(row a).trans (eb _ _ _ _ m ea fv).2⟩

/-- Every live point either touches a partner of e or is itself
    a partner of f. The two outcomes come from reading its address. -/
theorem lr_split (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (s : Productive K e f o)
    (et : Links K e t) (pt : Partner K e t)
    (c : Coupled K D) (fu : D f u) (pu : Partner K e u) (xz : Links K x z) :
    (∃ a, Partner K e a ∧ Links K x a) ∨ Partner K f x := by
  have path : PathEquation K e f o (JointStop K e f o) := g
  have addr := contact_addresses path et
  rcases lr_touch ho cov et pt (addr x) with hit|zero
  · exact .inl hit
  have quiet (a : X) (pa : Partner K e a) : ¬ Links K x a :=
    fun xa => ho a ((total_on_line zero pa.aligned).mp xa)
  have ax := lr_other ho cov g s et c fu pu quiet
  obtain ⟨v,xv⟩ := c.1 x
  have av : Aligned (Links K) e v := by
    obtain ⟨_,_,m,eu⟩ := pu
    exact total_on_axis m eu (four_aligned c.bridge fu xv ax)
  have pv := (cov v av).resolve_left (by
    intro eq
    subst v
    exact (c.bridge.origin xv).mpr ho z xz)
  exact .inr (total_orbit_transfer (c.lift path addr) fu xv pu pv)

theorem lr_first_extend (loc : lr_first K e f) (pa : Partner K e a)
    (xa : Links K x a) (xz : Links K x z) :
    ∃ y w, ReflectsAt K e f x y ∧ ReflectsAt K e f z w ∧ Links K y w := by
  obtain ⟨M,N,m,ea⟩ := pa
  obtain ⟨u,ux⟩ := m.2.1.2.1 x
  obtain ⟨v,vz⟩ := m.1.2.1 z
  obtain ⟨b,d,ub,vd,bd⟩ :=
    loc u v ((m.link ea ux).mpr (links_swap xa)) ((m.swap.link ux vz).mpr xz)
  obtain ⟨y,by'⟩ := m.2.1.1 b
  obtain ⟨w,dw⟩ := m.1.1 d
  exact ⟨y,w,reflect_move m.swap ux by' ub,reflect_move m vz dw vd,(m.swap.link by' dw).mp bd⟩

/-- Reflections on the first neighborhood suffice for every edge.
    Only when both endpoints lie on the f line do we need the
    reflected mark itself, already forced by one tested edge. -/
theorem lr_first_edges (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (et : Links K e t) (pt : Partner K e t)
    (near : lg_near K e) (loc : lr_first K e f) : LocalEdges K e f := by
  have pop : Populated K :=
    et.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  have s := g.productive.mp pop
  obtain ⟨_,yf⟩ := lr_first_hit et loc
  obtain ⟨_,_,c,fu,pu⟩ :=
    lr_push ho cov (lr_second ho cov g et pt near yf) (links_swap yf)
  intro x z xz
  rcases lr_split ho cov g s et pt c fu pu xz with ⟨_,pa,xa⟩|⟨_,_,m,fx⟩
  · exact lr_first_extend loc pa xa xz
  rcases lr_split ho cov g s et pt c fu pu (links_swap xz) with ⟨_,pa,za⟩|⟨_,_,n,fz⟩
  · obtain ⟨w,y,zw,xy,wy⟩ := lr_first_extend loc pa za (links_swap xz)
    exact ⟨y,w,xy,zw,links_swap wy⟩
  have fe := reflect_symm (lr_pin ho cov g s et c fu pu loc)
  obtain ⟨y,ey⟩ := m.1.1 e
  obtain ⟨w,ew⟩ := n.1.1 e
  have zw := reflect_move n fz ew fe
  exact ⟨y,w,reflect_move m fx ey fe,zw,links_swap ((zw _ _ _ _ m ey fx).2.mpr (links_swap xz))⟩

theorem lr_first_iff (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (et : Links K e t) (pt : Partner K e t)
    (near : lg_near K e) : LocalEdges K e f ↔ lr_first K e f :=
  ⟨fun loc x z _ xz => loc x z xz,lr_first_edges ho cov g et pt near⟩

#print axioms lr_first
#print axioms lr_first_hit
#print axioms lr_cross
#print axioms lr_cross_all
#print axioms lr_read
#print axioms lr_other
#print axioms lr_pin
#print axioms lr_split
#print axioms lr_first_extend
#print axioms lr_first_edges
#print axioms lr_first_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
