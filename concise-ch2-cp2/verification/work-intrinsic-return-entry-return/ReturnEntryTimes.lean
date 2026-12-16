import ReturnEntryProduct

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

variable {a' b' x' y' z' t' u' : Y}

/-- Reading an axis value through the quotient chart does not
identify distinct reference labels. -/
theorem ent_inj (h : cpx_base Q e o M) (s : sc_pair Q D D)
    (d : Bridge (ProbeHit Q D) R F)
    (ra : Radial Q e a) (rb : Radial Q e b) (da : F a a') (db : F b a') : a=b := by
  have row := (lm_twist_row h.1 s).mp ((ir_push_row d da db).mpr (fun _ => Iff.rfl))
  apply ent_pin h ra rb
  intro H J p
  exact ⟨fun ⟨w,ew,wa⟩ => ⟨w,ew,h.1 _ _ ((row w).mp (h.1 _ _ wa))⟩,
    fun ⟨w,ew,wb⟩ => ⟨w,ew,h.1 _ _ ((row w).mpr (h.1 _ _ wb))⟩⟩

theorem ent_forward (h : cpx_base Q e o M) (s : sc_pair Q D D)
    (d : Bridge (ProbeHit Q D) R F) (de : F e E) (p : Spine R E I O)
    (rx : Radial Q e x) (dx : F x x') : Radial R E x' :=
  (p.aligned_axis _).mp ((ir_aligned d de dx).mp
    ⟨x,(lm_twist_ray h.1 s).mpr rx,fun _ => Iff.rfl⟩)

/-- Multiplication evaluated entirely in the original labels agrees
with the product of the recovered projective chart. -/
theorem ent_times (h : cpx_base Q e o M) (ok : ent_datum Q)
    (s : sc_pair Q D D) (g : uc_base (ProbeHit Q D) e o N)
    (d : Bridge (ProbeHit Q D) R F) (de : F e E) (dz : F o O)
    (p : Spine R E I O) (sep : ∀ u v, SameRow R u v → u=v)
    (ra : Radial Q e a) (rx : Radial Q e x) (ry : Radial Q e y)
    (da : F a a') (dx : F x x') (dy : F y y') :
    ent_mul (ent_kernel Q e) e a x y ↔ Times R E I a' x' y' := by
  have start := ent_forward h s d de p rx dx
  have zero := (ent_facts h).1
  suffices ∃ z z', Radial Q e z ∧ F z z' ∧ ent_mul (ent_kernel Q e) e a x z ∧
      Times R E I a' x' z' by
    obtain ⟨z,z',rz,df,m,t⟩ := this
    constructor
    · intro w
      obtain rfl := ent_times_unique h m w
      exact sep _ _ (d.same_row df dy) ▸ t
    intro w
    obtain rfl := p.incidence.rays.single t w
    exact ent_inj h s d rz ry df dy ▸ m
  rcases (ent_facts h).2.2.1 a ra with rfl|⟨⟨_,_,m,ea⟩,_⟩
  · obtain rfl := sep _ _ (d.same_row da dz)
    exact ⟨_,_,zero_axis zero,dz,ent_zero_mul h x,p.times_zero_left start⟩
  obtain ⟨j,je⟩ := m.2.1.2.1 e
  obtain ⟨z,xz⟩ := m.1.1 x
  obtain ⟨z',df⟩ := d.left z
  have pair := ir_pair d ((phl_pair h.1 s g).mp m)
  exact ⟨z,z',ent_radial h m xz rx,df,(ent_action h ok m ea je xz rx).2,
    sc_product p pair ⟨_,_,de,da,ea⟩ start ⟨_,_,dx,df,xz⟩⟩

#print axioms ent_inj
#print axioms ent_forward
#print axioms ent_times
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
