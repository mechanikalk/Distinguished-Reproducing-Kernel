import ReturnArithmeticReading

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
theorem ap_divide (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (rb : Aligned Q e b) (na : ¬ SameRow Q a o) : ∃ t, am_mul Q e o t a b := by
  obtain ⟨i,_,_,_,_,ia,_⟩ := am_inverse w ra na
  obtain ⟨t,bi,_⟩ := am_total w rb i
  exact ⟨t,am_compose w bi ia (am_one_right w rb)⟩

/-- Scale a single reading to copy the other one. Their sum is then
    computed on that one line and transferred by parallel comparison. -/
theorem ap_add (w : rw_marked Q e o f M D P) (h : ap_value Q e o x t a)
    (k : ap_value Q e o y t b) (xy : IntrinsicSum Q x y z) (ab : IntrinsicSum Q a b c) :
    ap_value Q e o z t c := by
  have g := an_group w
  have zero := g.reversible.zero g.origin
  rcases ag_classify w t with ot|⟨r,tr⟩
  · have ao := ap_unique w h (ap_null w ot x)
    have bo := ap_unique w k (ap_null w ot y)
    have oc := g.single (zero o).1 ((ag_rows w ao bo am_refl).mp ab)
    exact ap_compat w (ap_null w ot z) am_refl am_refl oc
  have nt : ¬ Origin Q t := fun q => q _ tr
  have same {u v} (p : IntrinsicSum Q x u v) (tu : Same Q t y u) : Same Q t z v :=
    g.reversible.compatible nt (fun _ _ => Iff.rfl) tu xy p
  rcases ag_classify w a with oa|⟨r,ar⟩
  · have ao := (am_is_zero w).mp oa
    have xo := ap_equal w nt (ap_compat w h am_refl am_refl ao) (ap_zero w t)
    have zy := g.reversible.compatible nt xo (fun _ _ => Iff.rfl) xy (zero y).1
    have bc := g.single (zero b).1 ((ag_rows w ao am_refl am_refl).mp ab)
    exact ap_compat w (ap_change w k zy) am_refl am_refl bc
  obtain ⟨i,ia⟩ := ap_divide w h.1 k.1 (fun ao => (am_is_zero w).mpr ao _ ar)
  have ri := ad_axis w ia
  obtain ⟨u,ix,_⟩ := am_total w ri x
  have yu := ap_equal w nt k (ap_linear w h ix ia)
  obtain ⟨j,ej⟩ := g.reversible.total e i
  have rj := an_sum_axis w am_unit ri ej
  obtain ⟨v,jx,_⟩ := am_total w rj x
  obtain ⟨d,ja,_⟩ := am_total w rj a
  have xv := ad_right w g ej am_one_left ix jx
  have ad := ad_right w g ej am_one_left ia ja
  exact ap_compat w (ap_change w (ap_linear w h jx ja) (same xv yu))
    am_refl am_refl (g.single ad ab)

theorem ap_swap (w : rw_marked Q e o f M D P)
    (h : ap_value Q e o x y a) (s : am_star Q e o a b) : ap_value Q e o y x b := by
  have rb := am_star_axis w (am_star_rev w s)
  refine ⟨rb,?_⟩
  intro t u tx
  obtain ⟨i,ri,ti,_⟩ := am_star_total w (ad_axis w tx)
  obtain ⟨v,iy,_⟩ := am_total w ri y
  obtain ⟨k,at',_⟩ := am_total w h.1 t
  have eq : Q k e ↔ Q a i := ar_right w ti at' (am_one_left (e := e))
  exact (ar_sym w).trans ((am_adjoint w ti tx iy).trans
    ((h.2 iy).trans (eq.symm.trans (((am_character w h.1).mp s t k at').trans (ar_sym w)))))

#print axioms ap_divide
#print axioms ap_add
#print axioms ap_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
