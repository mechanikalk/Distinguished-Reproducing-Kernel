import ReturnOrbitCriteria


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
variable {L : X → X → X → Prop}

/-- Supply both marked frames without picking new marks on either
link relation. The second motion is obtained by reversing the input
of the first. -/
theorem oc_both (g : uc_process P e o N) (k : Equivalent P (Links K))
    (l : Agree L (Dual P e false)) :
    Equivalent (po_flip P o) (Links L) ∧
    oc_frame (Links K) e o N ∧ oc_frame (Links L) e o (Chain (po_neg P o) N) ∧
    (∀ x, ¬ Links K x x) ∧ Links L e e ∧
    (∀ x y z, N x y → IntrinsicSum (Links K) e x z → SameRow (Links K) y z) ∧
    (∀ x y z, Chain (po_neg P o) N x y → Chain (po_neg P o) N y z → SameRow (Links L) x z) := by
  have p := po_pole (co_motion.mp (mt_equivalent.mp (uc_equivalent.mp g)))
  have opp : Equivalent (po_flip P o) (Links L) := fun x y =>
    (p x y).trans (or_congr (l.edges x y) (l.edges y x)).symm
  have first := cf_move_base k g.1
  have second := cf_other g.1 opp (fun _ _ => links_swap)
  have live := mt_clean first.1 first.2.1 first.2.2.1 first.2.2.2
  have ee := (opp e e).mp (cf_calibrated g.1)
  exact ⟨opp,oc_backward (cf_plain first),oc_backward second,live,ee,
    fun _ _ _ xy xz => cf_translation first xy xz,
    (cf_reflect (cf_unmarked second).2.2.2 ee).2⟩

/-- Bootstrap the same observations on the two resulting link tables.
All observations at the specified marks and motions can be read back
together at independently chosen depths. -/
theorem oc_again (s : rf_solution Q e K L) :
    oc_datum Q ∧ oc_datum (Links K) ∧ oc_datum (Links L) ∧
    ∃ o M D N,
      let P := ProbeHit Q D
      oc_frame Q e o M ∧ sc_pair Q D D ∧ uc_process P e o N ∧
      Equivalent P (Links K) ∧ Equivalent (po_flip P o) (Links L) ∧
      oc_frame (Links K) e o N ∧ oc_frame (Links L) e o (Chain (po_neg P o) N) ∧
      ∀ n m, fold_record K n (fold_record L m (
        oc_frame Q e o M ∧ oc_frame (Links K) e o N ∧
        oc_frame (Links L) e o (Chain (po_neg P o) N) ∧
        SumLaws Q o ∧ po_map Q o ∧ rf_solution Q e K L)) := by
  have input {R : X → X → Prop} (r : rf_solution R e K L) : oc_datum R :=
    ⟨(oc_equation.mp r).1.1,e,(oc_equation.mp r).1.2⟩
  obtain ⟨k,l,_⟩ := rf_again s
  obtain ⟨⟨test,o,M,h⟩,_,la⟩ := oc_equation.mp s
  obtain ⟨D,N,d,g,_⟩ := cf_normalize (oc_forward h) ((oc_products h).mp test)
  have co : co_test Q e o D N := ⟨h.1,d,mt_equivalent.mp (uc_equivalent.mp g)⟩
  have eq := (lm_output (er_marked.mp ⟨N,co_marked.mp co⟩) s).1
  have lp : Agree L (Dual (ProbeHit Q D) e false) :=
    fun x y z => (la x y z).trans (co_original_faces co false x y z)
  obtain ⟨opp,a,b,_⟩ := oc_both g eq lp
  have seed := (oc_source h).2.2.2
  refine ⟨input s,input k,input l,o,M,D,N,h,d,g,eq,opp,a,b,?_⟩
  exact cf_register _ ⟨h,a,b,cf_addition seed,cf_opposite seed,s⟩ _ _ _ _ _ s

#print axioms oc_both
#print axioms oc_again
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
