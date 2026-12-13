import NativeStateSymmetryBase

/-! Transfer of marked geometry and centrality by incidence correspondences. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidencePlane (Origin Radial Same Corner)
variable {X : Type} {Q P M N D : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

/-- Push a motion across a correspondence without choosing a point map. -/
def Transported (D M : X → X → Prop) (u v : X) :=
  ∃ x y, D x u ∧ M x y ∧ D y v

theorem transport_same (d : Bridge Q P D) (dk : D k l) (dx : D x u) (dy : D y v) :
    Same Q k x y ↔ Same P l u v :=
  ⟨d.same dk dx dy, d.flip.same dk dx dy⟩

theorem transport_total (d : Bridge Q P D) (m : ∀ x, ∃ y, M x y) (u : X) :
    ∃ v, Transported D M u v := by
  obtain ⟨x, dx⟩ := d.right u
  obtain ⟨y, my⟩ := m x
  obtain ⟨v, dy⟩ := d.left y
  exact ⟨v, x, y, dx, my, dy⟩

theorem transport_onto (d : Bridge Q P D) (m : ∀ y, ∃ x, M x y) (v : X) :
    ∃ u, Transported D M u v := by
  obtain ⟨y, dy⟩ := d.right v
  obtain ⟨x, mx⟩ := m y
  obtain ⟨u, dx⟩ := d.left x
  exact ⟨u, x, y, dx, mx, dy⟩

theorem transport_bridge (d : Bridge Q P D) (m : Bridge Q Q M) :
    Bridge P P (Transported D M) := by
  refine ⟨transport_total d m.left, transport_onto d m.right, ?_⟩
  rintro _ _ _ _ ⟨_, _, dx, mx, du⟩ ⟨_, _, dy, my, dv⟩
  exact (d.edge dx dy).symm.trans ((m.edge mx my).trans (d.edge du dv))

theorem transport_parallel (d : Bridge Q P D) (m : Generation.Parallel Q M) :
    Generation.Parallel P (Transported D M) := by
  refine ⟨transport_total d m.total, transport_onto d m.onto, ?_⟩
  rintro k _ _ _ _ nk ⟨_, _, dx, mx, du⟩ ⟨_, _, dy, my, dv⟩
  obtain ⟨w, dw⟩ := d.right k
  have nw : ¬ Origin Q w := fun h => nk ((d.origin dw).mp h)
  exact (transport_same d dw dx dy).symm.trans
    ((m.compare nw mx my).trans (transport_same d dw du dv))

theorem transport_slide (d : Bridge Q P D) (dk : D k l) (m : Slide Q k M) :
    Slide P l (Transported D M) := by
  refine ⟨transport_parallel d m.toParallel, ?_⟩
  rintro _ _ ⟨_, _, dx, mx, dy⟩
  exact d.same dk dx dy (m.along mx)

theorem transport_radial (d : Bridge Q P D) (r : RigidMap D) (de : D e g) (dx : D x u) :
    Radial Q e x ↔ Radial P g u := by
  constructor
  · intro h
    obtain ⟨_, t, _, rad⟩ := d.ray de h
    exact r.1 t dx ▸ rad
  · intro h
    obtain ⟨_, t, _, rad⟩ := d.flip.ray de h
    exact r.2 t dx ▸ rad

theorem transport_spine (p : Spine Q e f o) (d : Bridge Q P D) (r : RigidMap D)
    (de : D e g) (df : D f i) (doo : D o j) : Spine P g i j := by
  refine ⟨(d.origin doo).mp p.origin, ?_, fun h => p.unit ((d.origin de).mpr h),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨x, dx⟩ := d.right u
    have eq := p.pin ((d.origin dx).mpr hu)
    exact r.1 (eq ▸ dx) doo
  · intro u
    obtain ⟨x, dx⟩ := d.right u
    exact (transport_radial d r de dx).symm.trans
      ((p.low x).trans (transport_same d df doo dx))
  · intro u ru nu v
    obtain ⟨x, dx⟩ := d.right u
    obtain ⟨y, dy⟩ := d.right v
    have rx := (transport_radial d r de dx).mpr ru
    have nx : ¬ Origin Q x := fun h => nu ((d.origin dx).mp h)
    exact (transport_radial d r dx dy).symm.trans
      ((p.pencil rx nx y).trans (transport_radial d r de dy))
  · intro u v ru h
    obtain ⟨x, dx⟩ := d.right u
    obtain ⟨y, dy⟩ := d.right v
    exact (d.edge dy dx).mp
      (p.reverse ((transport_radial d r de dx).mpr ru) ((d.edge dx dy).mpr h))
  · obtain ⟨_, b, ef, fe, fix⟩ := p.exchange
    refine ⟨_, transport_bridge d b, ⟨e, f, de, ef, df⟩, ⟨f, e, df, fe, de⟩, ?_⟩
    intro k v ck rv
    obtain ⟨l, dl⟩ := d.right k
    obtain ⟨x, dx⟩ := d.right v
    have cl : Corner Q e f l :=
      ⟨(transport_same d de de dl).mpr ck.1, (transport_same d df df dl).mpr ck.2⟩
    exact ⟨x, x, dx, fix cl ((transport_radial d r dl dx).mpr rv), dx⟩
  · intro u
    obtain ⟨x, dx⟩ := d.right u
    obtain ⟨_, y, b, t, ry, back⟩ := p.orbits x
    obtain ⟨v, dy⟩ := d.left y
    refine ⟨_, v, transport_bridge d b, ⟨x, y, dx, t, dy⟩,
      (transport_radial d r de dy).mp ry, ?_⟩
    rintro w ⟨z, l, dz, mz, dl⟩ ne
    have eq := r.2 dl dy
    exact back z (eq ▸ mz) (fun h => ne (r.1 (h ▸ dx) dz))
  · intro u
    obtain ⟨x, dx⟩ := d.right u
    obtain ⟨_, y, m, xy, s⟩ := p.center x
    obtain ⟨v, dy⟩ := d.left y
    exact ⟨_, v, transport_slide d df m, ⟨x, y, dx, xy, dy⟩, d.same de doo dy s⟩
  · intro u ru nu
    obtain ⟨x, dx⟩ := d.right u
    have rx := (transport_radial d r de dx).mpr ru
    have nx : ¬ Origin Q x := fun h => nu ((d.origin dx).mp h)
    obtain ⟨_, w, m, hw, mw, ex⟩ := p.scale x rx nx
    obtain ⟨v, dw⟩ := d.left w
    exact ⟨_, v, transport_parallel d m, (d.origin dw).mp hw,
      ⟨w, w, dw, mw, dw⟩, ⟨e, x, de, ex, dx⟩⟩

theorem transport_central_single (c : Polar.Central Q e o) (d : Bridge Q P D)
    (single : ∀ {x y z}, D x y → D x z → y=z) (de : D e g) (doo : D o j) :
    Polar.Central P g j := by
  intro M N m n mo no a b u v ma nb mu nv
  obtain ⟨x, dx⟩ := d.right a
  obtain ⟨y, dy⟩ := d.right b
  obtain ⟨z, dz⟩ := d.right u
  obtain ⟨w, dw⟩ := d.right v
  have eq := c _ _ (transport_parallel d.flip m) (transport_parallel d.flip n)
    ⟨j, j, doo, mo, doo⟩ ⟨j, j, doo, no, doo⟩ x y z w
    ⟨g, a, de, ma, dx⟩ ⟨g, b, de, nb, dy⟩ ⟨b, u, dy, mu, dz⟩ ⟨a, v, dx, nv, dw⟩
  exact single (eq ▸ dz) dw

theorem transport_central (c : Polar.Central Q e o) (d : Bridge Q P D)
    (r : RigidMap D) (de : D e g) (doo : D o j) : Polar.Central P g j :=
  transport_central_single c d r.1 de doo

#print axioms Transported
#print axioms transport_same
#print axioms transport_total
#print axioms transport_onto
#print axioms transport_bridge
#print axioms transport_parallel
#print axioms transport_slide
#print axioms transport_radial
#print axioms transport_spine
#print axioms transport_central_single
#print axioms transport_central
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
