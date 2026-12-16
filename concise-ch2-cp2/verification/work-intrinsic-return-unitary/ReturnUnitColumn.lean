import ReturnMeetTower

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


/-- Moving the columns preserves the simultaneous action of the
column motion itself. -/
theorem uc_column (sym : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D) :
    sc_pair (ProbeHit Q D) D D :=
  lm_twist_pair sym d

/-- On the moved incidence two applications restore the original row. -/
theorem uc_twice (sym : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (sy : ∀ x y, ProbeHit Q D x y → ProbeHit Q D y x)
    (xy : D x y) (yz : D y z) : SameRow (ProbeHit Q D) x z :=
  (lm_twist_row sym d).mpr (fun t => (lm_iv sym d sy xy yz t).symm)

/-- A common positive column can be pulled back or pushed forward.
Different choices of its image agree because the first leg is onto. -/
theorem uc_common (d : sc_pair Q D D) :
    co_overlap Q H J ↔ co_overlap (ProbeHit Q D) H J := by
  constructor
  · rintro ⟨x,y,z,k,p,q,yk,zk⟩
    obtain ⟨a,ak⟩ := d.1.2.1 k
    exact ⟨x,y,z,a,p,q,⟨k,ak,yk⟩,⟨k,ak,zk⟩⟩
  rintro ⟨x,y,z,k,p,q,⟨a,ka,ya⟩,⟨b,kb,zb⟩⟩
  obtain ⟨u,uz⟩ := d.1.2.1 z
  exact ⟨x,y,z,a,p,q,ya,(d.2.2 uz ka).mp ((d.2.2 uz kb).mpr zb)⟩

theorem uc_column_line (sym : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D) :
    LineMotion Q H ↔ LineMotion (ProbeHit Q D) H := by
  have al (k x) : Aligned (ProbeHit Q D) k x ↔ Aligned Q k x :=
    exists_congr fun _ => and_congr (lm_twist_ray sym d) (lm_twist_row sym d)
  refine ⟨fun h => ⟨h.1,h.2.1,?_⟩,fun h => ⟨h.1,h.2.1,?_⟩⟩
  · intro x y xy k
    exact (al k _).trans ((h.2.2 xy k).trans (al k _).symm)
  intro x y xy k
  exact (al k _).symm.trans ((h.2.2 xy k).trans (al k _))

/-- The first leg survives any change of columns. Conjugate the
second leg by the column motion, with the reverse relation on exit. -/
theorem uc_conjugate (sym : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (h : sc_pair Q H H) : ∃ J, sc_pair (ProbeHit Q D) H J := by
  have m := sc_join (sc_join d h) (rb_shift_back d)
  refine ⟨_,(uc_column_line sym d).mp h.1,(uc_column_line sym d).mp m.1,?_⟩
  rintro x y u v xu ⟨j,⟨i,yi,ij⟩,vj⟩
  exact (rb_hit sym d yi x).trans ((h.2.2 xu ij).trans (rb_hit sym d vj u).symm)

/-- Once the two orders of the motions agree on rows, simultaneous
preservation is equivalent on both presentations. -/
theorem uc_column_iff (sym : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (c : rs_natural (ProbeHit Q D) D H) :
    sc_pair Q H H ↔ sc_pair (ProbeHit Q D) H H := by
  have col {a b : X} (row : SameRow (ProbeHit Q D) a b) (u : X) : Q u a ↔ Q u b := by
    have r := (lm_twist_row sym d).mp row
    exact ⟨fun h => sym _ _ ((r u).mp (sym _ _ h)),fun h => sym _ _ ((r u).mpr (sym _ _ h))⟩
  constructor
  · intro h
    have l := (uc_column_line sym d).mp h.1
    refine ⟨l,l,?_⟩
    intro x y u v xu yv
    obtain ⟨i,yi⟩ := d.1.1 y
    obtain ⟨j,vj⟩ := d.1.1 v
    obtain ⟨k,ik⟩ := h.1.1 i
    exact (rb_hit sym d yi x).trans ((h.2.2 xu ik).trans
      ((col (c yi yv vj ik) u).symm.trans (rb_hit sym d vj u).symm))
  intro h
  have l := (uc_column_line sym d).mpr h.1
  refine ⟨l,l,?_⟩
  intro x y u v xu yv
  obtain ⟨i,iy⟩ := d.1.2.1 y
  obtain ⟨j,ij⟩ := h.1.1 i
  obtain ⟨k,jk⟩ := d.1.1 j
  exact (rb_hit sym d iy x).symm.trans ((h.2.2 xu ij).trans
    ((rb_hit sym d jk u).trans (col (c iy ij jk yv) u)))

#print axioms uc_column
#print axioms uc_twice
#print axioms uc_common
#print axioms uc_column_line
#print axioms uc_conjugate
#print axioms uc_column_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
