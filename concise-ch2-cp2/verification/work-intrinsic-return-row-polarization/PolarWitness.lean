import PolarTotals
import TransportBoundary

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

open Concise.ContactInput

/-- The doubled unit is a total of opposite readings in each model.
    Only the second returns it in a single entry. This tests a single
    multiplier in that model, leaving global closure there undecided. -/
theorem pz_witness :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop) (e o d : X) (E O D : Y)
      (K L : X → X → X → Prop) (U V : Y → Y → Y → Prop),
      let missing :=
        shiftBy Q e e d ∧ oppositeTotal Q e K d ∧
        ¬ (∃ x, K x e d) ∧ ¬ (∃ x, L x e d) ∧
        ¬ pz_scale Q e o K d ∧ ¬ pz_scale Q e o L d ∧
        ¬ singleReturn Q e K ∧ ¬ stableColumn Q e K
      let returned :=
        shiftBy R E E D ∧ oppositeTotal R E U D ∧
        (∃ x, U x E D) ∧ (∃ x, V x E D) ∧
        pz_scale R E O U D ∧ pz_scale R E O V D
      ty_common Q e o K L ∧ tn_components Q e o ∧
      ty_common R E O U V ∧ tn_components R E O ∧
      (∀ c, oppositeTotal Q e K c ↔ complexRow Q e c) ∧
      (∀ c, oppositeTotal R E U c ↔ complexRow R E c) ∧
      (missing ∧ pure_record K (pure_record L missing)) ∧
      (returned ∧ pure_record U (pure_record V returned)) := by
  obtain ⟨X,Y,Q,R,e,o,_,_,_,_,E,O,_,_,_,_,w,n,miss,D,r,s,EE,rr,rs⟩ := tx_pair
  obtain ⟨d,ee⟩ := (an_group w).reversible.total e e
  have aw := an_sum_axis w am_unit am_unit ee
  have an := an_sum_axis n am_unit am_unit EE
  have fw := tl_pair w
  have fn := tl_pair n
  have absent : ¬ pz_cube Q e o d := by
    rintro ⟨x,y,xx,xy⟩
    exact miss ⟨d,x,y,ee,xx,xy⟩
  have present : pz_cube R E O D := ⟨r,s,rr,rs⟩
  have fail : ¬ singleReturn Q e (ac_compact Q e o) :=
    fun h => absent ((pz_single w fw).mp h d (rw_line.mpr aw))
  have record {A : Type} {G : A → A → Prop} {u : A} {F H : A → A → A → Prop}
      (sol : au_solution G u F H) {Z : Prop} (proof : Z) :
      Z ∧ pure_record F (pure_record H Z) := ⟨proof,(au_both sol).mpr proof⟩
  refine ⟨X,Y,Q,R,e,o,d,E,O,D,_,_,_,_,ty_build w,tn_build w,ty_build n,tn_build n,
    fun _ => pz_totals w fw,fun _ => pz_totals n fn,
    record (au_build w) ?_,record (au_build n) ?_⟩
  · exact ⟨(tl_add w).mpr ee,(pz_totals w fw).mpr (rw_line.mpr aw),
      fun h => absent ((pz_column w fw).mp h),
      fun h => absent ((pz_partner_column w fw).mp h),
      fun h => absent ((pz_scale_iff w fw aw).mp h),
      fun h => absent ((pz_partner_scale_iff w fw aw).mp h),
      fail,fun h => fail ((pz_stable w fw).mp h)⟩
  exact ⟨(tl_add n).mpr EE,(pz_totals n fn).mpr (rw_line.mpr an),
    (pz_column n fn).mpr present,(pz_partner_column n fn).mpr present,
    (pz_scale_iff n fn an).mpr present,(pz_partner_scale_iff n fn an).mpr present⟩

#print axioms pz_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
