import ReturnOnePaths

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
/-- Any distinguishing pair can be fixed before testing a single path. -/
def op_phase (Q : X → X → Prop) (e : X) (P : X → X → Prop) :=
  ∃ T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ i≠j

theorem op_prepare (fr : sgl_frame Q e o M) : ∃ P, op_phase Q e P := by
  obtain ⟨base,r⟩ := ent_marked.mp (sgl_exact.mp fr)
  obtain ⟨P,T,i,j,p,ei,je,ne⟩ := phl_motion ⟨cpx_read base,r⟩
  exact ⟨P,T,i,j,pmv_of p,ei,je,fun eq => ne (eq ▸ (show SameRow Q i i from fun _ => Iff.rfl))⟩

theorem op_link (fr : sgl_frame Q e o M) (phase : op_phase Q e P) :
    Concise.ContactInput.squares Q ↔ phl_read Q e P := by
  obtain ⟨base,r⟩ := ent_marked.mp (sgl_exact.mp fr)
  obtain ⟨T,i,j,t,ei,je,ne⟩ := phase
  have p := (cpx_pairs base).1 _ _ t
  have sep : ¬ SameRow Q i j := fun row => ne (ent_row_pin base (ls_image base p ei).1 row).symm
  exact ls_equivalent.trans (sgl_literal.trans (sgl_iff.trans (ent_iff.trans
    (pmx_contact_iff.trans (cpx_exact.trans (phl_marked ⟨cpx_read base,r⟩ p ei je sep))))))

/-- Each nonzero target supplies just one pair, with no quantification
    over other targets or over motions. -/
def op_cycle (Q : X → X → Prop) (e o : X) (P : X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨
    ∃ A B, pmv_pair Q A B ∧ A e a ∧ op_path P A B e a

theorem op_read (base : cpx_base Q e o M) (phase : op_phase Q e P)
    (cycle : op_cycle Q e o P) : phl_read Q e P := by
  obtain ⟨T,_,_,r,_⟩ := phase
  intro H J q
  obtain ⟨a,ha⟩ := q.1.1 e
  obtain ⟨ra,ne⟩ := ls_image base q ha
  obtain ⟨A,B,p,ea,path⟩ := (cycle a ra).resolve_left ne
  obtain ⟨b,c,d,z,be,bc,cz,da,dz⟩ :=
    op_replace base ((cpx_pairs base).1 _ _ r) ((cpx_pairs base).1 _ _ p) q ea ha path
  exact ⟨z,z,⟨c,⟨b,be,bc⟩,cz⟩,⟨a,ha,d,da,dz⟩,fun _ => Iff.rfl⟩

theorem op_every (fr : sgl_frame Q e o M) (phase : op_phase Q e P)
    (ok : Concise.ContactInput.squares Q) (p : pmv_pair Q A B) (ea : A e a) :
    op_path P A B e a := by
  have read := (op_link fr phase).mp ok
  have base := (ent_marked.mp (sgl_exact.mp fr)).1
  obtain ⟨_,_,_,r,_⟩ := phase
  exact op_from_read base ((cpx_pairs base).1 _ _ r) read ((cpx_pairs base).1 _ _ p) ea

theorem op_exact (fr : sgl_frame Q e o M) (phase : op_phase Q e P) :
    op_cycle Q e o P ↔ Concise.ContactInput.squares Q := by
  have base := (ent_marked.mp (sgl_exact.mp fr)).1
  constructor
  · exact fun cy => (op_link fr phase).mpr (op_read base phase cy)
  intro ok a ra
  rcases sgl_reach (sgl_required base) a ra with eq|⟨A,B,p,ea⟩
  · exact .inl eq
  exact .inr ⟨A,B,p,ea,op_every fr phase ok p ea⟩

theorem op_independent (part : ls_partial Q e o f M D) :
    (∃ P, op_phase Q e P) ∧
    ∀ P, op_phase Q e P → (ls_marked Q e o f M D ↔ op_cycle Q e o P) := by
  have fr := ls_partial_frame part
  refine ⟨op_prepare fr,fun _ phase => ?_⟩
  apply Iff.trans _ (op_exact fr phase).symm
  exact ⟨fun w => ls_literal.mpr ⟨e,o,M,f,D,w⟩,
    fun ok => ls_joint.mpr ⟨part,(ls_cycle_iff fr).mpr (ls_equivalent.mp ok)⟩⟩

#print axioms op_phase
#print axioms op_prepare
#print axioms op_link
#print axioms op_cycle
#print axioms op_read
#print axioms op_every
#print axioms op_exact
#print axioms op_independent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
