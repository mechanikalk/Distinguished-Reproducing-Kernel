import ReturnBareProduct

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
theorem ls_inv_live (w : ls_marked Q e o f M D) (inv : ls_inverse Q e a b) :
    Radial Q e a ∧ a≠o ∧ Radial Q e b ∧ b≠o := by
  obtain ⟨H,J,p,ea,be⟩ := inv
  have base := ls_base w
  have m := (cpx_pairs base).1 _ _ p
  exact ⟨(ls_image base m ea).1,(ls_image base m ea).2,ls_image base (rb_shift_back m) be⟩

theorem ls_inv_reverse (w : ls_marked Q e o f M D) (inv : ls_inverse Q e a b) :
    ls_inverse Q e b a := by
  obtain ⟨H,J,p,ea,be⟩ := inv
  exact ⟨_,_,pmv_of (rb_shift_back ((cpx_pairs (ls_base w)).1 _ _ p)),be,ea⟩

theorem ls_inv_iff (w : ls_marked Q e o f M D) :
    ls_inverse Q e a b ↔ ls_mul Q e o a b e := by
  constructor
  · exact fun h => .inr h
  rintro (⟨_,eq⟩|h)
  · exact ((ent_facts (ls_base w)).2.1 eq).elim
  exact h

theorem ls_inv_unique (w : ls_marked Q e o f M D)
    (h : ls_inverse Q e a b) (k : ls_inverse Q e a c) : b=c := by
  obtain ⟨A,B,p,ea,be⟩ := h
  obtain ⟨H,J,m,ha,ce⟩ := k
  have base := ls_base w
  have r := (cpx_pairs base).1 _ _ p
  have s := (cpx_pairs base).1 _ _ m
  obtain ⟨t,ct⟩ := p.1.1 c
  have row := ls_faithful base r s ea ha (fun _ => Iff.rfl) ct ce
  have bc := (ge_rows r be ct).mpr (fun z => (row z).symm)
  exact (ent_row_pin base (ls_image base (rb_shift_back r) be).1 bc).symm

/-- The very same motion supplies the right and left inverse and
    the adjoint, with no division or choice operation imported. -/
theorem ls_reversals (w : ls_marked Q e o f M D) (ra : Radial Q e a) (ne : a≠o) :
    ∃ H J b c, pmv_pair Q H J ∧ H e a ∧ H b e ∧ J c e ∧
      Radial Q e b ∧ b≠o ∧ Radial Q e c ∧ c≠o ∧
      ls_inverse Q e a b ∧ ls_inverse Q e b a ∧
      ls_mul Q e o a b e ∧ ls_mul Q e o b a e ∧
      ls_star Q e o a c ∧ ls_star Q e o c a ∧
      (∀ z, ls_mul Q e o a z e → z=b) ∧
      (∀ z, ls_mul Q e o z a e → z=b) ∧
      ∀ z, ls_star Q e o a z → z=c := by
  have base := ls_base w
  obtain ⟨H,J,p,ea⟩ := (sgl_reach (sgl_required base) a ra).resolve_left ne
  obtain ⟨b,be⟩ := p.1.2.1 e
  obtain ⟨c,ce⟩ := p.2.1.2.1 e
  have inv : ls_inverse Q e a b := ⟨H,J,p,ea,be⟩
  have star : ls_star Q e o a c := .inr ⟨H,J,p,ea,ce⟩
  have rev := ls_inv_reverse w inv
  obtain ⟨_,_,rb,nb⟩ := ls_inv_live w inv
  obtain ⟨rc,nc⟩ := ls_image base
    (rb_shift_back (sc_swap base.1 ((cpx_pairs base).1 _ _ p))) (b:=c) ce
  exact ⟨H,J,b,c,p,ea,be,ce,rb,nb,rc,nc,inv,rev,(ls_inv_iff w).mp inv,
    (ls_inv_iff w).mp rev,star,ls_star_reverse w star,
    fun _ h => ls_inv_unique w ((ls_inv_iff w).mpr h) inv,
    fun _ h => ls_inv_unique w (ls_inv_reverse w ((ls_inv_iff w).mpr h)) inv,
    fun _ h => ls_star_unique w ra h star⟩

#print axioms ls_inv_live
#print axioms ls_inv_reverse
#print axioms ls_inv_iff
#print axioms ls_inv_unique
#print axioms ls_reversals
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
