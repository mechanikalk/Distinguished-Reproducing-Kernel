import ReturnUnitBase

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


/-- Agreement of the possible outputs at a single input already
allows a moved incidence to be read at any chosen output. -/
theorem uc_local_hit (sym : ∀ x y, Q x y → Q y x)
    (rows : ∀ x y z, D x y → D x z → SameRow Q y z) (yv : D y v) (x : X) :
    ProbeHit Q D x y ↔ Q x v := by
  constructor
  · rintro ⟨u,yu,xu⟩
    exact sym _ _ ((rows y u v yu yv x).mp (sym _ _ xu))
  exact fun xv => ⟨v,yv,xv⟩

theorem uc_local_line (sym : ∀ x y, Q x y → Q y x) (d : LineMotion Q D)
    (rows : ∀ x y z, D x y → D x z → SameRow Q y z) :
    LineMotion (ProbeHit Q D) D := by
  have ray {a b : X} : Radial (ProbeHit Q D) a b ↔ Radial Q a b := by
    apply or_congr Iff.rfl
    apply not_congr
    constructor
    · rintro ⟨k,ak,bk⟩
      obtain ⟨v,kv⟩ := d.1 k
      exact ⟨v,(uc_local_hit sym rows kv a).mp ak,(uc_local_hit sym rows kv b).mp bk⟩
    rintro ⟨v,av,bv⟩
    obtain ⟨k,kv⟩ := d.2.1 v
    exact ⟨k,⟨v,kv,av⟩,⟨v,kv,bv⟩⟩
  have row {a b : X} : SameRow (ProbeHit Q D) a b ↔ SameRow Q a b := by
    constructor
    · intro h v
      obtain ⟨k,kv⟩ := d.2.1 v
      exact (uc_local_hit sym rows kv a).symm.trans ((h k).trans (uc_local_hit sym rows kv b))
    intro h k
    obtain ⟨v,kv⟩ := d.1 k
    exact (uc_local_hit sym rows kv a).trans ((h v).trans (uc_local_hit sym rows kv b).symm)
  have al (k x) : Aligned (ProbeHit Q D) k x ↔ Aligned Q k x :=
    exists_congr fun _ => and_congr ray row
  exact ⟨d.1,d.2.1,fun h k => (al k _).trans ((d.2.2 h k).trans (al k _).symm)⟩

/-- Symmetry on both presentations pairs the column motion with its
reverse on the moved incidence. -/
theorem uc_local_pair (sym : ∀ x y, Q x y → Q y x) (d : LineMotion Q D)
    (rows : ∀ x y z, D x y → D x z → SameRow Q y z)
    (sy : ∀ x y, ProbeHit Q D x y → ProbeHit Q D y x) :
    sc_pair (ProbeHit Q D) D (Reverse D) := by
  have h := uc_local_line sym d rows
  refine ⟨h,⟨h.2.1,h.1,fun r k => (h.2.2 r k).symm⟩,?_⟩
  intro x y u v xu vy
  exact (Iff.intro (sy x y) (sy y x)).trans ((uc_local_hit sym rows xu y).trans
    ((Iff.intro (sym y u) (sym u y)).trans (uc_local_hit sym rows vy u).symm))

/-- One surviving comparison makes the two directions of the motion
agree at a live input. Faithfulness extends that agreement to all rows. -/
theorem uc_local (sym : ∀ x y, Q x y → Q y x) (d : LineMotion Q D)
    (rows : ∀ x y z, D x y → D x z → SameRow Q y z)
    (keep : ∃ x y u v, D x u ∧ D y v ∧ Q x y ∧ Q u v)
    (g : uc_base (ProbeHit Q D) e o M) : sc_pair Q D D := by
  obtain ⟨x,y,u,v,xu,yv,xy,uv⟩ := keep
  obtain ⟨z,zx⟩ := d.2.1 x
  obtain ⟨w,wy⟩ := d.2.1 y
  have st := uc_stage g
  obtain ⟨_,_,_,_,_,trial⟩ := g.2.2.2.2
  have out := co_outside st.1 trial (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
  have pair := uc_local_pair sym d rows g.1
  have back := sc_swap g.1 pair
  have live : ¬ Origin (ProbeHit Q D) x := fun zero => zero w ⟨y,wy,xy⟩
  have eq : SameRow (ProbeHit Q D) u z :=
    ge_touch (ge_same_direction pair back xu zx) ⟨v,yv,uv⟩ (g.1 _ _ ⟨x,zx,sym _ _ xy⟩)
  refine ⟨d,d,?_⟩
  intro a i b j ab ij
  obtain ⟨c,ca⟩ := d.2.1 a
  have row := co_faithful st.1 st.2.1 (ex_live_e st.1 g.2.1) st.2.2.2.2 out
    g.2.2.2.1 pair back live xu zx eq ab ca
  exact (Iff.intro (sym a i) (sym i a)).trans ((uc_local_hit sym rows ca i).symm.trans
    ((Iff.intro (g.1 i c) (g.1 c i)).trans ((row i).symm.trans (uc_local_hit sym rows ij b))))

#print axioms uc_local_hit
#print axioms uc_local_line
#print axioms uc_local_pair
#print axioms uc_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

