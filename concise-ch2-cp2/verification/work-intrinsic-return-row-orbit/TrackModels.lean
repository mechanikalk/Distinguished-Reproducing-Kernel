import TrackPersist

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

/-- The signed tables used in this history are exactly those used to
    measure the orbit. Include a proved statement Z in the same record. -/
def trq_history (K L : X → X → X → Prop) (e o d : X) (Z : Prop) :=
  let Q := Links K
  edgeReturn Q ∧ rax_solution Q e K L ∧ Concise.ContactInput.readings Q e K L ∧
  IntrinsicSum Q e e d ∧ Z ∧
    ∃ g S, cu_history K L e g o S ∧ rg_decays K e g 3 2 ∧
      trq_persist Q e o d K L S ∧ trq_close Q e o d K L ∧
      pure_record K (pure_record L
        (edgeReturn Q ∧ trq_report Q e o d K L ∧
          (rg_decays K e g 3 2 ↔ trq_persist Q e o d K L S) ∧
          trq_persist Q e o d K L S ∧ Z))

theorem trq_record {S : Nat → X → Prop} {Z : Prop}
    (w : rw_marked (Links K) e o f M D P) (read : Concise.ContactInput.readings (Links K) e K L)
    (ee : IntrinsicSum (Links K) e e d) (hist : cu_history K L e g o S)
    (marks : tr_marks (Links K) e o) (proof : Z) : trq_history K L e o d Z := by
  have edge := ce_rows.mpr (rw_literal.mpr ⟨_,_,_,_,_,_,w⟩)
  have sol := au_criterion.mpr (show au_fixed (Links K) e K L from
    ⟨o,f,M,D,P,w,(tl_formula w).mp read⟩)
  have heat := (trm_decay_iff w hist.1).mpr marks
  have c := (trq_close_marks w read ee).mpr marks
  have eq := trq_history_iff w read hist ee
  have p := eq.mp heat
  exact ⟨edge,rax_solution_iff.mpr sol,read,ee,proof,g,S,hist,heat,p,c,
    (au_both sol).mpr ⟨edge,trq_build w read ee,eq,p,proof⟩⟩

/-- Both examples reproduce the old entries, add arbitrarily close
    observations on six new rows and satisfy the same decay criterion.
    Only one realizes the limiting input. -/
theorem trq_examples :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (U V : Y → Y → Y → Prop)
      (e o d : X) (i j c : Y),
      trq_history K L e o d
        ((¬ ∃ x, K x e d) ∧ (¬ ∃ x, L x e d) ∧
         (¬ ∃ s, cq_lub (Links K) e o (trq_orbit (Links K) e o d) s) ∧
         ¬ cq_decided (Links K) e o) ∧
      trq_history U V i j c
        ((∃ x, U x i c) ∧ (∃ x, V x i c) ∧
         ∃ s, trq_approach (Links U) i j c s ∧
           cq_lub (Links U) i j (trq_orbit (Links U) i j c) s ∧
           cq_cube (Links U) i j s c ∧
           ∀ x, trq_orbit (Links U) i j c x → ro_less (Links U) i j x s) := by
  obtain ⟨X,Y,K,L,U,V,e,o,_,_,i,j,_,_,_,_,_,_,_,_,w,v,_,_,r,t,m,n,miss,hit,⟨_,h⟩,⟨_,k⟩⟩ := tmh_pair
  obtain ⟨d,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨c,ii⟩ := (an_group v).reversible.total i i
  obtain ⟨ka,la,sup,_⟩ := trq_output_iff w r ee m
  obtain ⟨ub,vb,_,ap⟩ := trq_output_iff v t ii n
  obtain ⟨s,hs⟩ := ap.mp hit
  have ls := trq_approx_lub hs
  exact ⟨X,Y,K,L,U,V,e,o,d,i,j,c,
    trq_record w r ee h m ⟨fun z => miss (ka.mpr z),fun z => miss (la.mpr z),
      fun z => miss (sup.mpr z),(cq_exclude w miss).1⟩,
    trq_record v t ii k n ⟨ub.mp hit,vb.mp hit,s,hs,ls,(trq_limit v ii ls).2,
      fun _ => trq_unreached v ii ls⟩⟩

#print axioms trq_history
#print axioms trq_record
#print axioms trq_examples
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
