import PolarReturn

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

/-- The two possible signs of contact detect the same unit diagonal.
    A negative unit cannot be the square length of a row. -/
theorem un_level (w : rw_marked Q e o f M D P) :
    ap_value Q e o x x e ↔ (Q x x ∨ ∃ n, IntrinsicSum Q x n o ∧ Q n x) := by
  obtain ⟨c,ec,_⟩ := (an_group w).inverse e
  have g := w.2.2.2.2.2.2.2
  have split := an_contact w ec
  constructor
  · intro h
    rcases split with ee|ce
    · exact .inl ((ap_contact h).mpr ee)
    obtain ⟨n,xn,_⟩ := (an_group w).inverse x
    exact .inr ⟨n,xn,(ap_contact (ap_linear w h ((an_left w ec).mpr xn)
      ((an_left w ec).mpr ec))).mpr ce⟩
  intro hit
  obtain ⟨a,v,_⟩ := ap_total w x x
  have pos : ¬ IntrinsicSum Q e a o :=
    fun s => am_one_live w (ro_proper w (ro_unit w).1 (ro_diag w v) s).1
  refine ap_compat w v am_refl am_refl ?_
  rcases hit with xx|⟨n,xn,nx⟩
  · have ae := (ap_contact v).mp xx
    rcases split with ee|ce
    · exact rw_touch g v.1 am_unit ae ee
    have ca := rw_touch g (an_axis w ec).1 v.1 ce ae
    exact (pos ((ag_rows w am_refl ca am_refl).mp ec)).elim
  obtain ⟨b,ab,ba⟩ := (an_group w).inverse a
  have nb := ap_linear w v ((an_left w ec).mpr xn) ((an_left w ec).mpr ab)
  have be := (ap_contact nb).mp nx
  rcases split with ee|ce
  · have r := rw_touch g nb.1 am_unit be ee
    exact (pos ((ag_rows w r am_refl am_refl).mp ba)).elim
  have bc := rw_touch g nb.1 (an_axis w ec).1 be ce
  exact an_unique w ((ag_rows w bc am_refl am_refl).mp ba) (an_swap w ec)

/-- Every admissible mark has length one in the arithmetic of the
    first mark. Neither the transverse labels nor the shifts need agree. -/
theorem un_norm (w : rw_marked Q e o f M D P) : rw_at Q a → ap_value Q e o a a e := by
  rintro ⟨u,_,_,_,_,p⟩
  obtain ⟨n,an,_⟩ := (an_group p).inverse a
  have uo := (am_is_zero w).mp (ra_origin p)
  exact (un_level w).mpr ((an_contact p an).imp id
    (fun na => ⟨n,(ag_rows w am_refl am_refl uo).mp an,na⟩))

#print axioms un_level
#print axioms un_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
