import ReturnCentralChart
import ReturnPhaseUnoriented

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

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

variable {x' y' t' a' : Y}

/-- A cell and its transpose agree precisely when the chart value
is fixed by adjoint. -/
theorem zcn_fixed (g : uc_base Q e o M) (d : Bridge Q R F) (de : F e E)
    (sep : ∀ a b, SameRow R a b → a=b) (distinct : DistinctAxis Q e)
    (p : Spine R E I O) (dx : F x x') (dy : F y y')
    (pair : Projective.pairing R E x' y' t') :
    ent_same Q x y y x ↔ Adjoint R E I t' t' := by
  apply (zcn_value g d de sep distinct p dx dy dy dx pair).trans
  refine ⟨fun r => pair_hermitian p pair r,?_⟩
  intro adj
  obtain ⟨_,_,rev,_⟩ := pair_value p y' x'
  exact adjoint_unique p (pair_hermitian p pair rev) adj ▸ rev

/-- An arbitrary paired chart motion can be tested on the original
labels. Every positive or negative reading matters at this one cell. -/
theorem zcn_read (g : uc_base Q e o M) (d : Bridge Q R F) (de : F e E)
    (sep : ∀ a b, SameRow R a b → a=b) (distinct : DistinctAxis Q e)
    (p : Spine R E I O) (anc : Anchor R E) (dx : F x x') (dy : F y y')
    (pair : Projective.pairing R E x' y' t')
    {L W : Y → Y → Prop} (m : sc_pair R L W) (ea : L E a')
    (keep : ∀ u v, ir_push (Reverse F) L x u → ir_push (Reverse F) W y v →
      ent_same Q x y u v) : CommutesAt R E I a' t' := by
  obtain ⟨u',xu⟩ := m.1.1 x'
  obtain ⟨v',yv⟩ := m.2.1.1 y'
  obtain ⟨u,du⟩ := d.right u'
  obtain ⟨v,dv⟩ := d.right v'
  exact (zcn_rotate p anc m ea xu yv pair).mp
    ((zcn_value g d de sep distinct p dx dy du dv pair).mp
      (keep _ _ ⟨_,_,dx,du,xu⟩ ⟨_,_,dy,dv,yv⟩))

/-- Preservation of one entry under every paired motion amounts
exactly to centrality of the corresponding scalar. -/
theorem zcn_one (g : uc_base Q e o M) (d : Bridge Q R F) (de : F e E) (dz : F o O)
    (sep : ∀ a b, SameRow R a b → a=b) (distinct : DistinctAxis Q e)
    (p : Spine R E I O) (anc : Anchor R E) (dx : F x x') (dy : F y y')
    (pair : Projective.pairing R E x' y' t') :
    (∀ A B, sc_pair Q A B → ∀ u v, A x u → B y v → ent_same Q x y u v) ↔
      ScalarCentre R E I t' := by
  constructor
  · intro keep a z ta
    have axis := rs_orbit_map d de dz sep (uc_initial g)
    rcases ct_partner axis (product_axes ta).2 with rfl|⟨L,W,m,ea⟩
    · exact p.incidence.rays.single (p.times_zero_right pair.1) ta ▸ p.times_zero_left pair.1
    obtain ⟨_,at',ta'⟩ := zcn_read g d de sep distinct p anc dx dy pair m ea
      (keep _ _ (ir_pair d.flip m))
    exact p.incidence.rays.single ta' ta ▸ at'
  intro cent A B m u v xu yv
  obtain ⟨u',du⟩ := d.left u
  obtain ⟨v',dv⟩ := d.left v
  have f := ir_pair d m
  obtain ⟨a,ea⟩ := f.1.1 E
  have ra := (p.aligned_axis _).mp (f.1.aligned ea)
  exact (zcn_value g d de sep distinct p dx dy du dv pair).mpr
    ((zcn_rotate p anc f ea ⟨_,_,dx,du,xu⟩ ⟨_,_,dy,dv,yv⟩ pair).mpr
      (ScalarCentre.at_point p cent pair.1 ra))

/-- Under central norms, simultaneous motions alone already detect
centrality. -/
theorem zcn_units (g : uc_base Q e o M) (d : Bridge Q R F) (de : F e E) (dz : F o O)
    (sep : ∀ a b, SameRow R a b → a=b) (distinct : DistinctAxis Q e)
    (p : Spine R E I O) (anc : Anchor R E) (dx : F x x') (dy : F y y')
    (pair : Projective.pairing R E x' y' t') (m : NormsCentral R E I)
    (keep : ∀ A, sc_pair Q A A → ∀ u v, A x u → A y v → ent_same Q x y u v) :
    ScalarCentre R E I t' := by
  refine fun {_ _} h => zph_centre p m pair.1 ?_ h
  intro a b ab unit
  have axis := rs_orbit_map d de dz sep (uc_initial g)
  obtain ⟨L,k,ea⟩ := rs_common p anc axis ⟨_,ab,unit⟩
  obtain ⟨_,at',ta⟩ := zcn_read g d de sep distinct p anc dx dy pair k ea
    (keep _ (ir_pair d.flip k))
  exact ⟨_,ta,at'⟩

#print axioms zcn_fixed
#print axioms zcn_read
#print axioms zcn_one
#print axioms zcn_units
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

