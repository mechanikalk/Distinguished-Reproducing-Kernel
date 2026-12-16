import ReturnForcedSense
import ReturnForcedSplit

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


variable {P R U V A B C T W : X → X → Prop}


/-- Carry both arguments by a pair. The reading is invariant even
    when the second argument is tested under a further motion. -/
theorem fj_invariant (g : fj_base Q e o M) (p : sc_pair Q U V) (xu : U x u)
    (yv : V y v) : fj_sense Q x y u v := by
  intro A B s t d ys vt
  obtain ⟨w,sw⟩ := p.2.1.1 s
  have row := fj_commute g (sc_swap g.1 p) d (show Chain A V y w from ⟨s,ys,sw⟩)
    (show Chain V A y t from ⟨v,yv,vt⟩)
  exact (p.2.2 xu sw).trans
    ⟨fun h => g.1 _ _ ((row u).mp (g.1 _ _ h)),fun h => g.1 _ _ ((row u).mpr (g.1 _ _ h))⟩

/-- For two probes the two input rows and their sum always have
    matching readings at the second probe. In the independent case
    add the representatives on the ray of their common contact. -/
theorem fj_realize (g : fj_base Q e o M) (nv : ¬ Origin Q v)
    (s : IntrinsicSum Q x b c) (y : X) :
    ∃ t w r, IntrinsicSum Q t w r ∧ fj_sense Q x y t v ∧
      fj_sense Q b y w v ∧ fj_sense Q c y r v := by
  have z := (fj_origin g).1
  have law := (fj_addition g).reversible
  rcases (fj_classify g y).2 with rfl|⟨k,yk⟩
  · have h (a : X) : fj_sense Q a y y v := by
      intro P R s' t' p ys _
      exact ⟨fun hit => ((sc_origin p ys).mp z _ (g.1 _ _ hit)).elim,
        fun hit => (z _ hit).elim⟩
    exact ⟨_,_,_,(law.zero z y).1,h x,h b,h c⟩
  have ny : ¬ Origin Q y := fun u => u k yk
  rcases fj_split g ny nv with al|⟨a,ay,av⟩
  · obtain ⟨U,V,p,yv⟩ := fj_access g ny nv al
    obtain ⟨t,xt⟩ := p.2.1.1 x
    obtain ⟨w,bw⟩ := p.2.1.1 b
    obtain ⟨r,cr⟩ := p.2.1.1 c
    have d := sc_swap g.1 p
    exact ⟨t,w,r,fj_linear g d xt bw cr s,fj_invariant g d xt yv,
      fj_invariant g d bw yv,fj_invariant g d cr yv⟩
  have na : ¬ Origin Q a := fun h => h y ay
  have same := rb_shift_meet g.1 (g.1 _ _ ay) (g.1 _ _ av)
  have read {i j : X} (al : Aligned Q a j) (r : Same Q y i j) : fj_sense Q i y j v := by
    apply fj_trans (fj_same_sense g.1 r)
    apply fj_transpose g.1
    rcases (fj_classify g j).2 with rfl|⟨p,jp⟩
    · exact fj_both_zero g.1 z z _ _
    exact fj_same_sense g.1 ((fj_four_change g na (fun u => u p jp) al y v).mpr same)
  obtain ⟨t,at',xt⟩ := fj_lift g ay x
  obtain ⟨w,aw,bw⟩ := fj_lift g ay b
  obtain ⟨r,sum⟩ := law.total t w
  exact ⟨t,w,r,sum,read at' xt,read aw bw,
    read (fj_add_ray g na at' aw sum) (law.compatible ny xt bw s sum)⟩

theorem fj_merge (g : fj_base Q e o M)
    (h : fj_sense Q x y u v) (j : fj_sense Q b y d v)
    (s : IntrinsicSum Q x b c) (t : IntrinsicSum Q u d a) : fj_sense Q c y a v := by
  have aux {i k l m n r y' v' : X} (nv : ¬ Origin Q v')
      (p : fj_sense Q i y' m v') (q : fj_sense Q k y' n v')
      (b1 : IntrinsicSum Q i k l) (b2 : IntrinsicSum Q m n r) : fj_sense Q l y' r v' := by
    obtain ⟨i',k',l',b3,a1,a2,a3⟩ := fj_realize g nv b1 y'
    have s1 := (fj_at g nv _ _).mp (fj_trans (fj_reverse_sense a1) p)
    have s2 := (fj_at g nv _ _).mp (fj_trans (fj_reverse_sense a2) q)
    intro _ _ _ _ pair l₀ r₀
    exact fj_trans a3 (fj_same_sense g.1 ((fj_addition g).reversible.compatible nv s1 s2 b3 b2)) pair l₀ r₀
  intro _ _ _ _ pair l₀ r₀
  rcases (fj_classify g v).2 with eq|⟨w,vw⟩
  · rcases (fj_classify g y).2 with eq'|⟨w,yw⟩
    · exact fj_both_zero g.1 ((fj_classify g _).1.mpr eq') ((fj_classify g _).1.mpr eq) _ _ pair l₀ r₀
    exact fj_reverse_sense (aux (fun z => z _ yw) (fj_reverse_sense h) (fj_reverse_sense j) t s) pair l₀ r₀
  exact aux (fun z => z _ vw) h j s t pair l₀ r₀

#print axioms fj_invariant
#print axioms fj_realize
#print axioms fj_merge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
