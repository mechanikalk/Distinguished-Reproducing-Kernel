import ReturnEntryDatum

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

/-- Changing the column convention just reindexes the probes. -/
theorem ent_back_probe (d : sc_pair Q D D) :
    Chain H (ProbeHit Q D) x y ↔ Chain (Chain H (Reverse D)) Q x y := by
  constructor
  · rintro ⟨a,xa,b,yb,ab⟩
    obtain ⟨c,ca⟩ := d.1.2.1 a
    exact ⟨c,⟨a,xa,ca⟩,(d.2.2 ca yb).mpr ab⟩
  rintro ⟨c,⟨a,xa,ca⟩,cy⟩
  obtain ⟨b,yb⟩ := d.1.1 y
  exact ⟨a,xa,b,yb,(d.2.2 ca yb).mp cy⟩

theorem ent_front_probe (d : sc_pair Q D D) :
    Chain H Q x y ↔ Chain (Chain H D) (ProbeHit Q D) x y := by
  constructor
  · rintro ⟨a,xa,ay⟩
    obtain ⟨b,yb⟩ := d.1.1 y
    obtain ⟨c,ac⟩ := d.1.1 a
    exact ⟨c,⟨a,xa,ac⟩,b,yb,(d.2.2 ac yb).mp ay⟩
  rintro ⟨c,⟨a,xa,ac⟩,b,yb,cb⟩
  exact ⟨a,xa,(d.2.2 ac yb).mpr cb⟩

theorem ent_twist (h : cpx_base Q e o M) (d : sc_pair Q D D)
    (g : uc_base (ProbeHit Q D) e o N) :
    ent_same (ProbeHit Q D) x y u v ↔ ent_same Q x y u v := by
  have b := (cpx_marked.mpr (oc_backward (cf_plain g))).1
  constructor
  · intro a H J p
    have test := (phl_pair h.1 d g).mp (sc_join ((cpx_pairs h).1 H J p) d)
    exact (ent_front_probe d).trans ((a _ _ (pmv_of test)).trans (ent_front_probe d).symm)
  intro a H J p
  have m := (phl_pair h.1 d g).mpr ((cpx_pairs b).1 H J p)
  have test := sc_join m (rb_shift_back d)
  exact (ent_back_probe d).trans ((a _ _ (pmv_of test)).trans (ent_back_probe d).symm)

/-- The normalized kernel values stay literally the same on both
incidence conventions. This requires no assumption of commutativity. -/
theorem ent_twist_kernel (h : cpx_base Q e o M) (d : sc_pair Q D D)
    (g : uc_base (ProbeHit Q D) e o N) :
    ent_kernel (ProbeHit Q D) e x y t ↔ ent_kernel Q e x y t :=
  and_congr (lm_twist_ray h.1 d) (ent_twist h d g)

#print axioms ent_back_probe
#print axioms ent_front_probe
#print axioms ent_twist
#print axioms ent_twist_kernel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
