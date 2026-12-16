import ReturnPositiveLabMotion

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

/-- A paired motion fixing the reference row fixes every row of
its first component. A possible exceptional row is handled by
alignment alone, without assuming a reverse motion. -/
theorem pmv_fixed (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y)
    (m : pmv_pair Q M N) (ee : M e e) (xz : M x z) : SameRow Q x z := by
  rcases pmv_spread sym m xz with row|sep
  · exact row
  have ex : Aligned Q e x := ⟨_,sep e e ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  have only (a : X) (same : ∀ y, Aligned Q y x ↔ Aligned Q y a) : SameRow Q o a := by
    apply (pmv_cover axes ((same _).mp ex)).resolve_right
    rintro ⟨_,_,p,ea⟩
    apply outside
    intro y
    obtain ⟨v,yv⟩ := m.1.1 y
    rcases pmv_spread sym m yv with fixed|off
    · have yx : Aligned Q y x := ⟨_,sep _ _ yv fixed,fun _ => Iff.rfl⟩
      exact total_aligned_flip ((p.1.2.2 ea y).mpr ((same _).mp yx))
    exact ⟨_,off _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  exact fun t => (only x (fun _ => Iff.rfl) t).symm.trans (only z (m.1.2.2 xz) t)

/-- Once the first component is fixed, every occupied row of
the second is fixed. An empty row lies on all directions, so both
its representatives must belong to the one exceptional row. -/
theorem pmv_other (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y)
    (m : pmv_pair Q M N) (ee : M e e) (yv : N y v) : SameRow Q y v := by
  obtain ⟨a,r,row⟩ := m.2.1.aligned yv
  rcases r with eq|miss
  · subst a
    exact row
  have empty : Origin Q y := by
    intro x yx
    obtain ⟨u,xu⟩ := m.1.1 x
    have fixed := pmv_fixed sym axes outside m ee xu
    have same := pmv_next sym m xu fixed yv (sym _ _ yx)
    exact miss ⟨x,yx,(row x).mpr ((same x).mp yx)⟩
  have every (k : X) : Aligned Q k y :=
    ⟨y,.inr (fun ⟨t,_,yt⟩ => empty t yt),fun _ => Iff.rfl⟩
  have only (b : X) (all : ∀ k, Aligned Q k b) : SameRow Q o b := by
    apply (pmv_cover axes (all e)).resolve_right
    rintro ⟨_,_,p,eb⟩
    exact outside (fun k => total_aligned_flip ((p.1.2.2 eb k).mpr (all k)))
  exact fun t => (only y every t).symm.trans
    (only v (fun k => (m.2.1.2.2 yv k).mp (every k)) t)

/-- A preimage of the reference has a forward return from the
reference. If neither that preimage nor its predecessor is
reached directly, both have the exceptional row. Their images
then have the same row too, by the positive comparison law. -/
theorem pmv_return (axes : ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y) (m : pmv_pair Q M N) (ae : M a e) :
    ∃ H J, pmv_pair Q H J ∧ H e a := by
  have ea := total_aligned_flip (m.1.aligned ae)
  rcases pmv_cover axes ea with oa|direct
  · obtain ⟨z,za⟩ := m.1.2.1 a
    rcases pmv_cover axes ((m.1.2.2 za e).mpr ea) with oz|⟨_,_,p,ez⟩
    · obtain ⟨b,r,row⟩ := ea
      rcases r with eq|miss
      · subst b
        exact pmv_replace (pmv_of (sc_refl Q)) (rfl : e=e) row
      have empty : Origin Q a := by
        intro t at'
        obtain ⟨w,tw⟩ := m.2.1.1 t
        have zt := (oz t).mp ((oa t).mpr at')
        exact miss ⟨w,m.2.2 ae tw at',(row w).mpr (m.2.2 za tw zt)⟩
      exact False.elim (outside fun k => total_aligned_flip ((m.1.2.2 ae k).mp
        ⟨a,.inr (fun ⟨t,_,h⟩ => empty t h),fun _ => Iff.rfl⟩))
    exact ⟨_,_,pmv_join p m,z,ez,za⟩
  exact direct

/-- Reflection is forced by forward reach along a single axis,
up to at most one exceptional label, and another direction.
No origin, row uniqueness, chart, products or step are used. -/
theorem pmv_reflect (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y) (m : pmv_pair Q M N) : sc_pair Q M N := by
  obtain ⟨a,ae⟩ := m.1.2.1 e
  obtain ⟨H,J,p,ea⟩ := pmv_return axes outside m ae
  have both := pmv_join p m
  have ee : Chain H M e e := ⟨a,ea,ae⟩
  refine ⟨m.1,m.2.1,?_⟩
  intro x y u v xu yv
  refine ⟨m.2.2 xu yv,?_⟩
  intro uv
  obtain ⟨i,ix⟩ := p.1.2.1 x
  obtain ⟨j,jy⟩ := p.2.1.2.1 y
  have ri := pmv_fixed sym axes outside both ee (show Chain H M i u from ⟨x,ix,xu⟩)
  have rj := pmv_other sym axes outside both ee (show Chain J N j v from ⟨y,jy,yv⟩)
  exact p.2.2 ix jy (sym _ _ ((rj i).mpr (sym _ _ ((ri v).mpr uv))))


#print axioms pmv_fixed
#print axioms pmv_other
#print axioms pmv_return
#print axioms pmv_reflect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
