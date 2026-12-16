import RowAreaResults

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

/-- The admissible row relation can encode either the level +1 or the
    level -1 of the pairing. The unit's self-contact decides the sign. -/
def td_sign (Q : X → X → Prop) (e o y b : X) :=
  (Q e e ∧ SameRow Q b y) ∨ (¬ Q e e ∧ IntrinsicSum Q y b o)

/-- Translate one side of the relation. The whole row must be reproduced
    on the other side, for all representatives of the translation. -/
def td_transport (Q : X → X → Prop) (b x u : X) :=
  ∀ k l, IntrinsicSum Q k b l → (Q x k ↔ Q u l)

theorem td_sign_exists (w : rw_marked Q e o f M D P) (y : X) :
    ∃ b, td_sign Q e o y b := by
  rcases rt_decide w with h|h
  · exact ⟨y,.inl ⟨h,am_refl⟩⟩
  obtain ⟨b,yb,_⟩ := (an_group w).inverse y
  exact ⟨b,.inr ⟨h,yb⟩⟩

theorem td_reverse (w : rw_marked Q e o f M D P) (sign : td_sign Q e o y b) :
    td_sign Q e o b y := by
  rcases sign with ⟨h,s⟩|⟨h,s⟩
  · exact .inl ⟨h,am_rev s⟩
  exact .inr ⟨h,an_swap w s⟩

theorem td_level (w : rw_marked Q e o f M D P) (sign : td_sign Q e o y b) :
    ∃ s, Q s e ∧ am_star Q e o s s ∧ am_mul Q e o s y b := by
  rcases sign with ⟨h,s⟩|⟨h,s⟩
  · exact ⟨e,h,am_star_one,am_move w am_one_left am_refl am_refl (am_rev s)⟩
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  exact ⟨n,(an_contact w en).resolve_left h,an_self w en,(an_left w en).mpr s⟩

/-- Translation of the probe shifts the level of the original row.
    This identity holds at the pole as well as at regular inputs. -/
theorem td_shift (w : rw_marked Q e o f M D P) (se : Q s e)
    (ss : am_star Q e o s s) (sy : am_mul Q e o s y b)
    (xy : ap_value Q e o x y a) (ea : IntrinsicSum Q e a q)
    (kb : IntrinsicSum Q k b l) (xl : ap_value Q e o x l r)
    (qs : am_mul Q e o q s z) : Q x k ↔ SameRow Q r z := by
  have rs := ad_axis w sy
  obtain ⟨m,xk,_⟩ := ap_total w x k
  obtain ⟨t,sa,_⟩ := am_total w rs a
  have xb := ah_right w xy ss sy (ah_reverse w xy.1 sa)
  obtain ⟨i,mt⟩ := (an_group w).reversible.total m t
  have ir := ap_unique w (ah_add_right w xk xb kb mt) xl
  have tm := an_swap w ((ag_rows w am_refl am_refl ir).mp mt)
  have ts := an_swap w (ag_distrib w ea (am_one_right w rs) sa (ah_reverse w rs qs))
  refine (ap_contact xk).trans (((ac_level w xk.1 rs se).symm).trans ?_)
  exact ⟨fun ms => (an_group w).single ((ag_rows w am_refl ms am_refl).mp tm) ts,
    (an_group w).cancel tm ts⟩

theorem td_pole (w : rw_marked Q e o f M D P) (sign : td_sign Q e o y b)
    (xy : ap_value Q e o x y a) (kb : IntrinsicSum Q k b o) :
    Q x k ↔ IntrinsicSum Q e a o := by
  obtain ⟨s,se,ss,sy⟩ := td_level w sign
  obtain ⟨q,rq,ea,_⟩ := ah_sum w am_unit xy.1
  obtain ⟨z,qs,_⟩ := am_total w rq s
  have hit := td_shift w se ss sy xy ea kb (ap_null w (ra_origin w) x) qs
  have nz : ¬ SameRow Q s o := fun so => ra_origin w e ((so e).mp se)
  refine hit.trans ⟨fun oz => ?_,fun eo => ?_⟩
  · have qo := ((am_zero w qs).mp (am_rev oz)).resolve_right nz
    exact (ag_rows w am_refl am_refl qo).mp ea
  exact am_rev ((am_zero w qs).mpr (.inl ((an_group w).single ea eo)))

theorem td_unique (w : rw_marked Q e o f M D P)
    (xu : td_transport Q b x u) (xv : td_transport Q b x v) : SameRow Q u v := by
  intro l
  obtain ⟨k,bk⟩ := (an_group w).reversible.onto b l
  have kb := an_swap w bk
  exact (xu k l kb).symm.trans (xv k l kb)

#print axioms td_sign
#print axioms td_transport
#print axioms td_sign_exists
#print axioms td_reverse
#print axioms td_level
#print axioms td_shift
#print axioms td_pole
#print axioms td_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

