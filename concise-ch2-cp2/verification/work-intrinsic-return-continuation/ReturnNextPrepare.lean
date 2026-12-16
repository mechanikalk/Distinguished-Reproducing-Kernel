import ReturnNextLaw
import ReturnNextInfiniteCover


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

variable {L : X → X → X → Prop} {S T U V : X → Prop}
variable {put : Nat → X} {C : Nat → X × X → X}

/-- All current outputs of either table. -/
def nx_labels (K L : X → X → X → Prop) (S : X → Prop) (z : X) :=
  cl_emits K S z ∨ cl_emits L S z

theorem nx_finite (du : Partners K L e f o) (fs : Batch S) : Batch (nx_labels K L S) := by
  have r := datum_returns_at du.1
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have g := sd_pair_dual du
  have table (a b : X) : ∃ d, L a b d ∧ ∀ w, L a b w → w=d := by
    obtain ⟨d,_,h,only⟩ := dual_value p anc ab false a b
    exact ⟨d,(g _ _ _).mpr h,fun w cell => only w ((g _ _ _).mp cell)⟩
  have image := script_sign_image (cl_pairs fs fs) (fun i z => L i.1 i.2 z)
    (fun i _ => (table i.1 i.2).imp fun _ h => h.1)
    (fun i _ _ _ a b => by
      obtain ⟨_,_,one⟩ := table i.1 i.2
      exact (one _ a).trans (one _ b).symm)
  apply cl_union (cl_finite r fs)
  apply Release.reindex image
  intro z
  exact ⟨fun ⟨a,b,sa,sb,h⟩ => ⟨(a,b),⟨sa,sb⟩,h⟩,fun ⟨i,sm,h⟩ => ⟨_,_,sm.1,sm.2,h⟩⟩

/-- Add a compact preimage at the unit for each distinct output.
    Least index is used solely to specify one finite set. -/
def nx_prepare (K L : X → X → X → Prop) (e : X) (put : Nat → X) (S : X → Prop) (x : X) :=
  (S x ∨ x=e) ∨ ∃ d, nx_labels K L S d ∧ ∃ n, K (put n) e d ∧
    (∀ m, K (put m) e d → n ≤ m) ∧ put n=x

theorem nx_prepared (du : Partners K L e f o) (onto : ∀ x, ∃ n, put n=x) (fs : Batch S) :
    Batch (nx_prepare K L e put S) ∧
    ∀ d, nx_labels K L S d → cl_emits K (nx_prepare K L e put S) d := by
  have r := datum_returns_at du.1
  obtain ⟨p,_,_,ag⟩ := geometry r
  let P := fun d x => ∃ n, K (put n) e d ∧ (∀ m, K (put m) e d → n ≤ m) ∧ put n=x
  have get (d : X) (hd : nx_labels K L S d) : ∃ x, P d x := by
    have acc : ∃ x, K x e d := by
      rcases hd with ⟨a,b,_,_,h⟩|⟨a,b,_,_,h⟩
      · obtain ⟨_,⟨_,_,add⟩,cu⟩ := (ag _ _ _).mp h
        exact pp_emit r ((p.incidence.projective_plus p.moves _ _ _).mp add).1 cu
      exact nx_positive du h
    obtain ⟨x,xe⟩ := acc
    obtain ⟨j,eq⟩ := onto x
    have decide (n : Nat) : K (put n) e d ∨ ¬ K (put n) e d := by
      obtain ⟨u,h⟩ := Escape.table_value r (put n) e
      rcases axis_split p (lg_radial r.2 h) (lg_radial r.2 xe) with g|ne
      · exact .inl (g ▸ h)
      exact .inr fun l => ne (datum_functional r.datum _ _ _ _ h l)
    obtain ⟨n,ok,min⟩ := nx_inf_least (fun i => K (put i) e d) decide ⟨j,show K (put j) e d from eq.symm ▸ xe⟩
    exact ⟨_,n,ok,min,rfl⟩
  constructor
  · refine cl_union (Release.insert e fs) (script_sign_image (nx_finite du fs) P get ?_)
    rintro d _ x y ⟨i,l,mi,rfl⟩ ⟨j,h,mj,rfl⟩
    exact congrArg put (Nat.le_antisymm (mi j h) (mj i l))
  intro d hd
  obtain ⟨_,n,ok,min,rfl⟩ := get d hd
  exact ⟨put n,e,.inr ⟨d,hd,n,ok,min,rfl⟩,.inl (.inr rfl),ok⟩

#print axioms nx_labels
#print axioms nx_finite
#print axioms nx_prepare
#print axioms nx_prepared
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
