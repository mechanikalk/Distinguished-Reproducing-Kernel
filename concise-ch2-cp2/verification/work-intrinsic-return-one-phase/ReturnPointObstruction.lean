import ReturnPointCopies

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

variable {M N H J : X → X → Prop}

/-- If a row has only one name, it cannot have the constructed
    second name. This implication uses neither choice nor a decision
    procedure for equality. -/
theorem pt_single {A : pt_names e o}
    (unique : ∀ B, SameRow (pt_pull e o Q) B A → B=A)
    (ne : pt_get A ≠ e) (no : pt_get A ≠ o) : False := by
  have u := unique (.inl (pt_get A)) (fun _ => Iff.rfl)
  have v := unique (.inr ⟨pt_get A,ne,no⟩) (fun _ => Iff.rfl)
  have eq := u.trans v.symm
  let first : pt_names e o → Prop := Sum.rec (fun _ => True) (fun _ => False)
  exact Eq.mp (congrArg first eq) True.intro

theorem pt_opposite (w : ls_marked Q e o f M D) :
    ∃ n, n≠e ∧ n≠o ∧ ¬ ∃ t, Q e t ∧ Q n t := by
  have fr := (ls_frame.mp ⟨f,D,w⟩).1
  have datum := ls_input.mp ⟨e,o,M,f,D,w⟩
  obtain ⟨_,n,en,sep⟩ := mg_law_on_names datum fr
  have p := (cf_opposite (cf_unmarked (pure_back_frames.mp fr)).2.2.2).1
  obtain ⟨r,no⟩ := ls_image (ls_base w) p en
  have ne : n≠e := fun h => sep (h.symm ▸ (show SameRow Q e e from fun _ => Iff.rfl))
  exact ⟨n,ne,no,r.resolve_left (fun eq => ne eq.symm)⟩

/-- No live choice of reference in the enlarged table can have a
    separated radial axis. The opposite of the old unit has two names
    and is still radial at any candidate with a unique name. -/
theorem pt_no_axis (w : ls_marked Q e o f M D) (A : pt_names e o)
    (live : ¬ Origin (pt_pull e o Q) A) (dist : DistinctAxis (pt_pull e o Q) A) : False := by
  have zero := (ent_facts (ls_base w)).1
  have no : pt_get A ≠ o := by
    intro eq
    have z : Origin Q (pt_get A) := eq.symm ▸ zero
    exact live (fun t h => z (pt_get t) h)
  have must : ¬ pt_get A ≠ e :=
    fun ne => pt_single (Q:=Q) (A:=A) (fun _ => dist (.inl rfl)) ne no
  obtain ⟨n,ne,nz,off⟩ := pt_opposite w
  have r : Radial (pt_pull e o Q) A (.inl n) := by
    right
    rintro ⟨t,at',nt⟩
    apply must
    intro eq
    have h : Q (pt_get A) (pt_get t) := at'
    exact off ⟨pt_get t,Eq.mp (congrArg (fun z => Q z (pt_get t)) eq) h,nt⟩
  exact pt_single (Q:=Q) (A:=Sum.inl n) (fun _ => dist r) ne nz

theorem pt_no_squares (w : ls_marked Q e o f M D) :
    ¬ Concise.ContactInput.squares (pt_pull e o Q) := by
  intro ok
  obtain ⟨a,_,_,_,_,fr⟩ := ls_literal.mp ok
  have base := ls_base fr
  exact pt_no_axis w a (ex_live_e base.1 base.2.1) fr.2.2.2.2.2.2.2.1

theorem pt_no_solution (w : ls_marked Q e o f M D) (a : pt_names e o)
    (K L : pt_names e o → pt_names e o → pt_names e o → Prop) :
    ¬ rf_solution (pt_pull e o Q) a K L := by
  intro sol
  obtain ⟨z,m,g,d,h⟩ := ls_back sol
  exact pt_no_squares w (ls_literal.mpr ⟨a,z,m,g,d,h⟩)

#print axioms pt_single
#print axioms pt_opposite
#print axioms pt_no_axis
#print axioms pt_no_squares
#print axioms pt_no_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
