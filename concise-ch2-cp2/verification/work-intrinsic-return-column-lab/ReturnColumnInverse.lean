import ReturnColumnAxis
import ReturnRowIndex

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

variable {M N A B H J P T U V : X → X → Prop}
/-- A paired motion fixing the reference row fixes every row of
its first component. A possible exceptional row is handled by
alignment alone, without assuming a reverse motion. -/
theorem cc_fixed (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y)
    (m : pmv_pair Q M N) (ee : M e e) (xz : M x z) : SameRow Q x z := by
  rcases pmv_spread sym m xz with row|sep
  · exact row
  have ex : Aligned Q e x := ⟨_,sep e e ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  have only (a : X) (same : ∀ y, Aligned Q y x ↔ Aligned Q y a) : SameRow Q o a := by
    apply (axes ((same _).mp ex)).resolve_right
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
theorem cc_other (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y)
    (m : pmv_pair Q M N) (ee : M e e) (yv : N y v) : SameRow Q y v := by
  obtain ⟨a,r,row⟩ := m.2.1.aligned yv
  rcases r with eq|miss
  · subst a
    exact row
  have empty : Origin Q y := by
    intro x yx
    obtain ⟨u,xu⟩ := m.1.1 x
    have fixed := cc_fixed sym axes outside m ee xu
    have same := pmv_next sym m xu fixed yv (sym _ _ yx)
    exact miss ⟨x,yx,(row x).mpr ((same x).mp yx)⟩
  have every (k : X) : Aligned Q k y :=
    ⟨y,.inr (fun ⟨t,_,yt⟩ => empty t yt),fun _ => Iff.rfl⟩
  have only (b : X) (all : ∀ k, Aligned Q k b) : SameRow Q o b := by
    apply (axes (all e)).resolve_right
    rintro ⟨_,_,p,eb⟩
    exact outside (fun k => total_aligned_flip ((p.1.2.2 eb k).mpr (all k)))
  exact fun t => (only y every t).symm.trans
    (only v (fun k => (m.2.1.2.2 yv k).mp (every k)) t)

/-- A preimage of the reference has a forward return from the
reference. If neither that preimage nor its predecessor is
reached directly, both have the exceptional row. Their images
then have the same row too, by the positive comparison law. -/
theorem cc_return (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y) (m : pmv_pair Q M N) (ae : M a e) :
    ∃ H J, pmv_pair Q H J ∧ H e a := by
  have ea := total_aligned_flip (m.1.aligned ae)
  rcases axes ea with oa|direct
  · obtain ⟨z,za⟩ := m.1.2.1 a
    rcases axes ((m.1.2.2 za e).mpr ea) with oz|⟨_,_,p,ez⟩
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
up to at most one exceptional row, and another direction.
No origin, row uniqueness, chart, products or step are used. -/
theorem cc_reflect (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y) (m : pmv_pair Q M N) : sc_pair Q M N := by
  obtain ⟨a,ae⟩ := m.1.2.1 e
  obtain ⟨H,J,p,ea⟩ := cc_return axes outside m ae
  have both := pmv_join p m
  have ee : Chain H M e e := ⟨a,ea,ae⟩
  refine ⟨m.1,m.2.1,?_⟩
  intro x y u v xu yv
  refine ⟨m.2.2 xu yv,?_⟩
  intro uv
  obtain ⟨i,ix⟩ := p.1.2.1 x
  obtain ⟨j,jy⟩ := p.2.1.2.1 y
  have ri := cc_fixed sym axes outside both ee (show Chain H M i u from ⟨x,ix,xu⟩)
  have rj := cc_other sym axes outside both ee (show Chain J N j v from ⟨y,jy,yv⟩)
  exact p.2.2 ix jy (sym _ _ ((rj i).mpr (sym _ _ ((ri v).mpr uv))))



theorem cc_reach (w : rw_grid Q e o D P) {x} (ex : Aligned Q e x) :
    SameRow Q o x ∨ ∃ H J, pmv_pair Q H J ∧ H e x := by
  rcases w.2 _ ex with r|⟨H,J,i,_,_,p,ei,ix,_⟩
  · exact .inl (fun t => (r t).symm)
  exact .inr ⟨_,_,pmv_join p p,i,ei,ix⟩

theorem cc_step (w : rw_marked Q e o f M D P) : pmx_step Q e o M :=
  ⟨w.2.1,w.2.2.1,fun x u xu => (w.2.2.2.2.2.2.1 x u xu).elim Or.inr (fun h => .inl h.1)⟩

theorem cc_pairs (w : rw_marked Q e o f M D P) {H J} (p : pmv_pair Q H J) : sc_pair Q H J := by
  have nf : ¬ Origin Q f := fun z =>
    pmx_live w.1 (cc_step w) ((w.2.2.2.2.1.origin w.2.2.2.2.2.1).mp z)
  exact cc_reflect w.1 (cc_reach w.2.2.2.2.2.2.2) (ge_off w.1 nf w.2.2.2.1) p

theorem cc_moves (w : rw_marked Q e o f M D P) : ¬ rb_still Q e := by
  obtain ⟨T,i,j,p,ei,je,ne⟩ := w.2.2.2.2.2.2.2.1
  have s := cc_pairs w p
  intro stop
  have ri := stop _ _ s _ ei
  have rj := stop _ _ (rb_shift_back (sc_swap w.1 s)) _ je
  exact ne fun t => (ri t).symm.trans (rj t)

#print axioms cc_fixed
#print axioms cc_other
#print axioms cc_return
#print axioms cc_reflect
#print axioms cc_reach
#print axioms cc_step
#print axioms cc_pairs
#print axioms cc_moves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
