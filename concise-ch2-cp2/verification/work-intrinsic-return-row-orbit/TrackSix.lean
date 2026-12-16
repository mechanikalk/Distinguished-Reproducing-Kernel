import TrackBalance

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- The six rows of a step strictly above the unit are distinct. The
    middle comparison follows from twice the shifted input falling
    below the unit and twice the reciprocal rising above it. -/
theorem trs_six (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (ee : IntrinsicSum Q e e d)
    (hx : trq_orbit Q e o d x) (xy : trq_move Q e o d x y)
    (et : IntrinsicSum Q e t y) (ut : IntrinsicSum Q u t o)
    (ka : K t e a) (lb : L u e b) (ex : ro_less Q e o e x) :
    ro_less Q e o u o ∧ ro_less Q e o o t ∧ ro_less Q e o t b ∧
    ro_less Q e o b e ∧ ro_less Q e o e x ∧ ro_less Q e o x y ∧
    ro_less Q e o y a ∧ ro_less Q e o a d := by
  have py := xy.2.1
  have step := (trq_grow w ee hx).2.2 _ xy
  have ey := ro_trans w ex step
  have ot := (ro_translate w ((an_group w).reversible.zero (ra_origin w) e).2 et).mpr ey
  have pt := (ro_pos_iff w).mpr ot
  obtain ⟨cube,ab⟩ := (trm_at w read py et ut).mp ⟨ka,lb⟩
  have ya := (cq_grow w py cube).1 ey
  have ad := trq_under w ee (trq_push hx xy) cube
  have pb := trm_inv_pos w (cq_pos w py cube) ab
  have ba := ah_reverse w (cq_axis w pb) ab
  have be := (ro_dilate w pb (am_one_right w (cq_axis w pb)) ba).mp (ro_trans w ey ya)
  refine ⟨⟨t,pt,ut⟩,ot,?_,be,ex,step,ya,ad⟩
  obtain ⟨s,yy,ys⟩ := cube
  have rs := cq_axis w (ro_times w py py yy)
  have sa := (ro_dilate w (ro_times w py py yy) (am_one_right w rs)
    (ah_reverse w rs ys)).mp ey
  obtain ⟨v,yv,_⟩ := am_total w (cq_axis w py) t
  have rt := cq_axis w pt
  have tv := (ro_dilate w pt (am_one_right w rt) (ah_reverse w rt yv)).mp ey
  obtain ⟨k,yt⟩ := (an_group w).reversible.total y t
  have ks := (ro_translate w yt (ag_distrib w et (am_one_right w (cq_axis w py)) yv yy)).mp tv
  obtain ⟨r,td,_⟩ := am_total w rt d
  have tt := (rc_mul_step w ee (am_one_right w rt)).mp td
  have re := (ro_translate w (az_rotate w et tt yt) ee).mpr (ro_trans w ks (ro_trans w sa ad))
  obtain ⟨j,bd,_⟩ := am_total w (cq_axis w pb) d
  have ej := (ro_dilate w pb ba bd).mp ad
  have rd := cq_axis w (trq_two w ee)
  exact (ro_dilate w (trq_two w ee) (ah_reverse w rd td) (ah_reverse w rd bd)).mpr
    (ro_trans w re ej)

#print axioms trs_six
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
