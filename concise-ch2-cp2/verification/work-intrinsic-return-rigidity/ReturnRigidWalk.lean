import ReturnRigidAxis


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

/-- The last step into the reference, and the terminal radial bound,
    can be used without choosing a common length for all diagrams. -/
theorem rr_layer (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e) :
    ∃ S, sx_layer Q e S ∧ S e ∧ ∀ x, S x → x=e ∨ x=o := by
  rcases h.2.2.1 e e (.inl rfl) (.inl rfl) with eq|eq|⟨_,_,_,_,_,_,_,_,_,_,w,hit,ret⟩
  · exact (neq eq).elim
  · exact (neq eq).elim
  obtain ⟨_,r,_⟩ := rb_trace w
  exact ⟨_,sc_layer r,hit,fun _ hx => (rr_axis h neq fixed ee).2.1 _ (ret _ hx)⟩

theorem rr_start (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e) :
    ∃ D f, Bridge Q Q D ∧ D e f ∧ sx_quiet Q e f := by
  obtain ⟨_,r,hit,_⟩ := rr_layer h neq fixed ee
  have last := r (fun S => S e → ∃ y, sx_quiet Q y e) (fun q => ⟨e,q⟩)
    (fun _ _ ⟨y,_,_,q⟩ => ⟨y,q⟩) hit
  obtain ⟨y,q⟩ := last
  obtain ⟨D,b,d,yb,p,_⟩ := rr_turn h neq fixed ee y
  obtain ⟨f,ef⟩ := d.left e
  have bf := rr_quiet d yb ef q
  refine ⟨D,f,d,ef,?_⟩
  rcases p with eq|eq
  · exact eq ▸ bf
  subst b
  obtain ⟨miss,axis,_⟩ := rr_axis h neq fixed ee
  intro t rt
  rcases axis t rt with eq|eq
  · subst t
    exact bf e (.inr fun ⟨k,ok,ek⟩ => miss ⟨k,ek,ok⟩)
  subst t
  exact bf o (.inl rfl)

theorem rr_compose (d : Bridge Q Q D) (m : Bridge Q Q M) :
    Bridge Q Q (fun a b => ∃ c, D a c ∧ M c b) := by
  constructor
  · intro x
    obtain ⟨c,xc⟩ := d.left x
    obtain ⟨y,cy⟩ := m.left c
    exact ⟨y,c,xc,cy⟩
  · intro y
    obtain ⟨c,cy⟩ := m.right y
    obtain ⟨x,xc⟩ := d.right c
    exact ⟨x,c,xc,cy⟩
  rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,f⟩
  exact (d.edge a c).trans (m.edge b f)

/-- If both marks carry loops, no quiet point can turn to the
    reference. Its prescribed address would force a contact. -/
theorem rr_away (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (oo : Q o o) (quiet : sx_quiet Q e x) :
    ∃ D, Bridge Q Q D ∧ D x o ∧ ∃ u, D u e ∧ (Q u e ∨ Q u o) := by
  obtain ⟨D,y,d,xy,p,u,a,ue,r,s⟩ := rr_turn h neq fixed ee x
  have hit : Q u e ∨ Q u o := by
    rcases (rr_axis h neq fixed ee).2.1 a r with eq|eq
    · subst a
      exact .inl ((s e r).mpr ee)
    subst a
    exact .inr ((s o r).mpr oo)
  refine ⟨D,d,?_,u,ue,hit⟩
  obtain rfl := p.resolve_left (by
    intro eq
    subst y
    have row := d.flip.same_row ue xy
    exact hit.elim (fun g => quiet e (.inl rfl) ((row e).mp g))
      (fun g => quiet o (.inr (rr_axis h neq fixed ee).1) ((row o).mp g)))
  exact xy

theorem rr_swap (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e) (oo : Q o o) :
    ∃ D, Bridge Q Q D ∧ D e o := by
  obtain ⟨D,f,d,ef,q⟩ := rr_start h neq fixed ee
  obtain ⟨T,t,fo,_⟩ := rr_away h neq fixed ee oo q
  exact ⟨_,rr_compose d t,f,ef,fo⟩

theorem rr_orbit (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e) (xx : Q x x) :
    ∃ D, Bridge Q Q D ∧ D e x := by
  obtain ⟨D,y,d,xy,p,_⟩ := rr_turn h neq fixed ee x
  rcases p with eq|eq
  · subst y
    exact ⟨_,d.flip,xy⟩
  subst y
  obtain ⟨M,m,eo⟩ := rr_swap h neq fixed ee ((d.edge xy xy).mp xx)
  exact ⟨_,rr_compose m d.flip,o,eo,xy⟩

#print axioms rr_layer
#print axioms rr_start
#print axioms rr_compose
#print axioms rr_away
#print axioms rr_swap
#print axioms rr_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
