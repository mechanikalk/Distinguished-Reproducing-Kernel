import NativeReplayRapid
import NativeReplayFinite

/-! Two putative limits have a common conjugate, hence the same
incidence tests on the radial. The zero strip separates them. -/
set_option genInjectivity false
set_option maxHeartbeats 2100000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Grid Origin Same Plus Conjugate)
open NativeCauchyScalars (sequenceConstant sequenceAdd sequenceStar)
variable {X : Type} {Q : X → X → Prop} {e f i x y z o : X} {u : Nat → X}

theorem DrawsTo.skip (h : DrawsTo Q e f i u x) (φ : Nat → Nat) (hp : ∀ n, n≤φ n) :
    DrawsTo Q e f i (fun n => u (φ n)) x :=
  ⟨h.1.skip φ hp,h.2.skip φ hp⟩

theorem RapidTests.extract (r : RapidTests Q e f i) (h : Drawings Q e f i u) :
    ∃ φ : Nat → Nat, (∀ n, n≤φ n) ∧ ∃ x, DrawsTo Q e f i (fun n => u (φ n)) x := by
  obtain ⟨φ,hφ,hf⟩ := h.rapid_subsequence
  obtain ⟨x,hx⟩ := r.finish hf
  exact ⟨φ,hφ,x,hf.drawings,hx⟩

theorem RapidTests.common_star (r : RapidTests Q e f i) (d : LeanDrawings Q e f i)
    (hx : DrawsTo Q e f i u x) (hy : Tends Q e f i u y) :
    ∃ z, Conjugate Q e f x z ∧ Conjugate Q e f y z := by
  obtain ⟨a,ha⟩ := drawings_iff.mp hx.1
  let v n := Classical.choose (d.conjugate (ha n))
  have hv : Stream Q e f i (sequenceStar a) v :=
    fun n => (Classical.choose_spec (d.conjugate (ha n))).1
  have hs n : Conjugate Q e f (u n) (v n) := (Classical.choose_spec (d.conjugate (ha n))).2
  obtain ⟨φ,hφ,z,hz⟩ := r.extract (drawings_iff.mpr ⟨_,hv⟩)
  have gy : DrawsTo Q e f i u y := ⟨hx.1,hy⟩
  exact ⟨z,r.star (hx.skip φ hφ) hz (fun _ => hs _),r.star (gy.skip φ hφ) hz (fun _ => hs _)⟩

theorem RapidTests.strip_grid (r : RapidTests Q e f i) (d : LeanDrawings Q e f i)
    (hx : DrawsTo Q e f i u x) (ho : Origin Q o) :
    ∃ a, Grid Q e f x o a := by
  obtain ⟨a,ha⟩ := drawings_iff.mp hx.1
  have hw : Written Q e f i 0 o := Written.zero ho
  let v n := Classical.choose (d.plus (ha n) hw)
  have hp n : Plus Q e f (u n) o (v n) := Classical.choose_spec (d.plus (ha n) hw)
  have hv : Stream Q e f i (sequenceAdd a (sequenceConstant 0)) v :=
    fun n => (ha n).add hw (hp n)
  have hs : DrawsTo Q e f i (fun _ => o) o :=
    drawsTo_iff.mpr ⟨sequenceConstant 0,fun _ => hw,stationary _⟩
  obtain ⟨φ,hφ,z,hz⟩ := r.extract (drawings_iff.mpr ⟨_,hv⟩)
  obtain ⟨w,_,hg,_⟩ := (RapidGraph.preserved r.plus (hx.skip φ hφ) hs hz (fun _ => hp _)).2
  exact ⟨w,hg⟩

theorem LeanPencils.same_star (p : LeanPencils Q e f)
    (hx : Conjugate Q e f x z) (hy : Conjugate Q e f y z) : Same Q e x y := by
  intro w hw
  exact ⟨fun h => p.reverse _ _ hy.1 ((hy.2.2 w hw).mpr
    ((hx.2.2 w hw).mp (p.reverse _ _ hw h))),
    fun h => p.reverse _ _ hx.1 ((hx.2.2 w hw).mpr
      ((hy.2.2 w hw).mp (p.reverse _ _ hw h)))⟩

theorem LeanPencils.strip_eq (p : LeanPencils Q e f)
    (hs : Same Q e y x) (hy : NativeIncidencePlane.Radial Q e y)
    (ho : Origin Q o) (hg : Grid Q e f x o z) : x=y := by
  have ht : Grid Q e f y o z :=
    ⟨hy,hg.2.1,fun w hw => (hs w hw).trans (hg.2.2.1 w hw),hg.2.2.2⟩
  exact (p.strip _ _ _ ho hg).symm.trans (p.strip _ _ _ ho ht)

def Separates (Q : X → X → Prop) (e f i : X) :=
  ∀ {u x y}, DrawsTo Q e f i u x → Tends Q e f i u y → x=y

theorem RapidTests.separates (r : RapidTests Q e f i)
    (d : LeanDrawings Q e f i) (p : LeanPencils Q e f) : Separates Q e f i := by
  intro u x y hx hy
  obtain ⟨_,gx,gy⟩ := r.common_star d hx hy
  obtain ⟨o,ho⟩ := d.origin
  obtain ⟨_,hg⟩ := r.strip_grid d hx ho
  exact p.strip_eq (p.same_star gy gx) gy.1 ho hg

#print axioms Separates
#print axioms RapidTests.common_star
#print axioms LeanPencils.same_star
#print axioms RapidTests.separates
end Concise.NativeIncidenceDiagram
