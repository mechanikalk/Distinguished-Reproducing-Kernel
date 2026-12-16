import TransportScalar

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

theorem tn_complex (r : SameRow Q a e) :
    complexRow Q a x ↔ Aligned Q e x := by
  apply Iff.trans _ rw_line
  exact ⟨fun h => h.imp (am_trans (am_rev r)) (fun no ⟨z,h,t⟩ => no ⟨z,(r z).mpr h,t⟩),
    fun h => h.imp (am_trans r) (fun no ⟨z,h,t⟩ => no ⟨z,(r z).mp h,t⟩)⟩

/-- Exchanging the two cells with the unit detects the fixed field.
    The choice of name for the unit has no effect. -/
theorem tn_real (w : rw_marked Q e o f M D P) (r : SameRow Q a e) :
    realRow Q a x ↔ am_star Q e o x x := by
  have aux (ax : Aligned Q e x) : matched Q x a a x ↔ am_star Q e o x x := by
    obtain ⟨y,_,xy,_,_⟩ := am_star_total w ax
    have p := ap_scalar w ax
    have m := ap_compat w p am_refl (am_rev r) am_refl
    have n := ap_compat w (ap_swap w p xy) (am_rev r) am_refl am_refl
    exact tl_match.trans ((tf_equal w m n).trans
      ⟨fun h => am_star_move w xy am_refl (am_rev h),
       fun s => am_star_congr w s xy am_refl⟩)
  exact ⟨fun h => (aux ((tn_complex r).mp h.1)).mp h.2,
    fun s => ⟨(tn_complex r).mpr (am_star_axis w s),(aux (am_star_axis w s)).mpr s⟩⟩

/-- Either evaluated table supplies the mark required to name the fields. -/
theorem tn_mark (s : au_solution Q e K L) (ha : AtUnit K a ∨ AtUnit L a) :
    ∀ x, (complexRow Q a x ↔ complexRow Q e x) ∧ (realRow Q a x ↔ realRow Q e x) := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp s
  have ae := ha.elim (rmark_unit s).1.mp (rmark_unit s).2.mp
  exact fun _ => ⟨(tn_complex ae).trans (tn_complex am_refl).symm,
    (tn_real w ae).trans (tn_real w am_refl).symm⟩

/-- Algebraic meaning of the two internal labels, including uniqueness
    on contact rows. Neither label mentions a completed field. -/
def tn_components (Q : X → X → Prop) (e o : X) :=
  ∃ n i, IntrinsicSum Q e n o ∧ am_mul Q e o i i n ∧
    complexRow Q e i ∧ ¬ realRow Q e i ∧
    ∀ x, complexRow Q e x →
      ∃ u v t, realRow Q e u ∧ realRow Q e v ∧ am_mul Q e o i v t ∧
        IntrinsicSum Q u t x ∧
        ∀ p q r, realRow Q e p → realRow Q e q → am_mul Q e o i q r →
          IntrinsicSum Q p r x → SameRow Q p u ∧ SameRow Q q v

theorem tn_build (w : rw_marked Q e o f M D P) : tn_components Q e o := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,_,ii,_,_,_,ne,ij,_,_⟩ := an_quarter w en
  have real {a : X} : realRow Q e a ↔ am_star Q e o a a := tn_real w am_refl
  refine ⟨n,i,en,ii,(tn_complex am_refl).mpr (ad_axis w ii),
    fun s => ne (am_star_congr w (real.mp s) ij am_refl),?_⟩
  intro x hx
  obtain ⟨u,v,t,hu,hv,iv,ut,uniq⟩ := ri_parts w en ii ((tn_complex am_refl).mp hx)
  exact ⟨u,v,t,real.mpr hu,real.mpr hv,iv,ut,fun _ _ _ p q => uniq _ _ _ (real.mp p) (real.mp q)⟩

theorem tn_from_rows (h : rows Q) :
    ∃ e o K L, ty_common Q e o K L ∧ tn_components Q e o ∧
      ∀ a, AtUnit K a ∨ AtUnit L a →
        ∀ x, (complexRow Q a x ↔ Aligned Q e x) ∧ (realRow Q a x ↔ am_star Q e o x x) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  refine ⟨_,_,_,_,ty_build w,tn_build w,?_⟩
  intro a m x
  have ae := m.elim (rmark_unit (au_build w)).1.mp (rmark_unit (au_build w)).2.mp
  exact ⟨tn_complex ae,tn_real w ae⟩

#print axioms tn_complex
#print axioms tn_real
#print axioms tn_mark
#print axioms tn_components
#print axioms tn_build
#print axioms tn_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
