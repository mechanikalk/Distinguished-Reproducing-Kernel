import ReturnIntersectionBasis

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

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}

theorem ix_pair_bridge (s : Start Q e f o) (d : Transport (Projective.pairing Q e) D) :
    Bridge Q Q D := by
  refine ⟨d.1,d.2.1,?_⟩
  intro x y u v l r
  obtain ⟨_,_,g,_⟩ := pair_value s.1.spine x y
  exact (pair_hit s.1.spine g).trans (pair_hit s.1.spine ((d.2.2 l r _).mp g)).symm

/-- Extend an ordered orthonormal pair to a change of axes. -/
theorem ix_change (s : Start Q e f o) (uu : Projective.pairing Q e u u e)
    (vv : Projective.pairing Q e v v e) (uv : Projective.pairing Q e u v o) :
    Transport (Projective.pairing Q e) (ReadAxes Q e f u v) := by
  have p := s.1.spine
  have a := s.from_contact
  obtain ⟨_,d,eu⟩ := (orbit_iff (show Pointed Q e from ⟨f,o,start_iff.mp s⟩)).mpr (ix_normal s uu)
  obtain ⟨_,jv⟩ := d.right v
  have n := normal_image d.flip jv (ix_normal s vv)
  have silent := (Reproduction.silent_iff p (normal_live p (ix_normal s uu))).mpr
    (square_zero_flip p uv)
  have perp : Same Q u o v := fun t r => ⟨fun g => (p.origin _ g).elim,fun g => (silent t r g).elim⟩
  have keep : PreservesProbes Q (Projective.pairing Q e) := by
    intro x y i j b z
    obtain ⟨_,_,l,_⟩ := pair_value p x y
    obtain ⟨_,_,r,_⟩ := pair_value p i j
    obtain rfl := (probe_equal p l r).mp b
    exact ⟨fun k => pair_unique p l k ▸ r,fun k => pair_unique p r k ▸ l⟩
  obtain ⟨_,m,ee,fj⟩ := second_action p a keep n
    (d.flip.same eu (p.bridge_pin d.flip) jv perp)
  have g := compose_bridge (ix_pair_bridge s m) d
  have l := axes_transport p a g ⟨_,ee,eu⟩ ⟨_,fj,jv⟩
  exact ⟨l.1,l.2.1,fun k w => axes_pair p a g ⟨_,ee,eu⟩ ⟨_,fj,jv⟩ k w⟩

/-- The same change of axes acts in both directions on generated points. -/
theorem ix_invariant (s : Start Q e f o) (a : idc_core Q e f o u) (b : idc_core Q e f o v)
    (d : Transport (Projective.pairing Q e) (ReadAxes Q e f u v)) {x y}
    (r : ReadAxes Q e f u v x y) : idc_core Q e f o x ↔ idc_core Q e f o y := by
  have cl := idc_closed Q e f o
  have forward {x y} (k : ReadAxes Q e f u v x y) (l : idc_core Q e f o x) :
      idc_core Q e f o y := by
    obtain ⟨_,_,i,j,g⟩ := k
    exact cl.2.2.2.2.2.2 (ix_pair s l a i) (ix_pair s l b j) g
  refine ⟨forward r,?_⟩
  intro l
  obtain ⟨_,ee⟩ := d.1 e
  obtain ⟨_,ff⟩ := d.1 f
  obtain ⟨_,_,g⟩ := s.1.spine.cover x
  obtain ⟨i,j⟩ := slot_axes s.1.spine g
  exact cl.2.2.2.2.2.2 (ix_pair s l (forward ee cl.1) ((d.2.2 r ee _).mp i))
    (ix_pair s l (forward ff (ix_upright s)) ((d.2.2 r ff _).mp j)) g

theorem ix_move (h : rf_law Q e o) (s : Start Q e f o) (u : idc_core Q e f o x) :
    ∃ D y, Bridge Q Q D ∧ D x y ∧ Radial Q e y ∧
      ∀ {a b}, D a b → (idc_core Q e f o a ↔ idc_core Q e f o b) := by
  have p := s.1.spine
  obtain ⟨_,_,g,i,r⟩ := p.orbits.transitive x
  rcases p.split r with z|k
  · have eq := p.pin ((g.origin i).mpr z)
    exact ⟨Eq,x,bridge_identity Q,rfl,eq.symm ▸ zero_axis p.origin,fun t => t ▸ Iff.rfl⟩
  obtain ⟨a,t,ua,aa,w,nt⟩ := ix_unit_vector h s u (fun z => k ((g.origin i).mp z))
  obtain ⟨b,ub,bb,ab⟩ := ix_mate s ua aa
  have change := ix_change s aa bb ab
  obtain ⟨_,ra,xa,_⟩ := pair_value p x a
  obtain ⟨_,rb,xb,_⟩ := pair_value p x b
  obtain ⟨_,m⟩ := p.product w.1 rb
  have eq := pair_unique p (scale_pairing_left p w xb m) ab
  have zero := PencilMoves.cancel_factor p.incidence.rays nt (eq ▸ m) (p.times_zero_right w.1)
  exact ⟨_,_,ix_pair_bridge s change,⟨_,_,xa,zero ▸ xb,p.row_zero ra⟩,ra,
    fun l => ix_invariant s ua ub change l⟩

/-- Restrict a relation to both arguments on the same predicate. -/
def ix_acts (U : X → Prop) (D : X → X → Prop) (x y : Subtype U) := D x.val y.val

theorem ix_bridge (d : Bridge Q Q D) (closed : ∀ {x y}, D x y → (U x ↔ U y)) :
    Bridge (idc_rel Q U) (idc_rel Q U) (ix_acts U D) := by
  refine ⟨?_,?_,fun a b => d.edge a b⟩
  · intro x
    obtain ⟨y,l⟩ := d.left x.val
    exact ⟨⟨y,(closed l).mp x.property⟩,l⟩
  intro y
  obtain ⟨x,l⟩ := d.right y.val
  exact ⟨⟨x,(closed l).mpr y.property⟩,l⟩

theorem ix_down {x y : Subtype U} (r : Radial Q x.val y.val) :
    Radial (idc_rel Q U) x y := by
  rcases r with eq|miss
  · exact .inl (Subtype.ext eq)
  exact .inr (fun ⟨z,g,j⟩ => miss ⟨z.val,g,j⟩)

/-- Transitivity on directions survives on the literal intersection. -/
theorem ix_homogeneous (h : rf_law Q e o) (s : Start Q e f o) :
    Homogeneous (idc_rel Q (idc_core Q e f o)) ⟨e,idc_unit Q e f o⟩ := by
  intro x
  obtain ⟨D,y,g,k,r,closed⟩ := ix_move h s x.property
  refine ⟨_,⟨y,(closed k).mp x.property⟩,ix_bridge g closed,k,ix_down r,?_⟩
  intro z l ne
  exact s.1.spine.thin (g.flip.same_row k (show D z.val y from l))
    (fun eq => ne (Subtype.ext eq))

#print axioms ix_pair_bridge
#print axioms ix_change
#print axioms ix_invariant
#print axioms ix_move
#print axioms ix_acts
#print axioms ix_bridge
#print axioms ix_down
#print axioms ix_homogeneous
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
