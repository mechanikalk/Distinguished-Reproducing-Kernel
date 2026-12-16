import GlueCandidate

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionGlue
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance SectionLimit CycleForms PhaseGrowth
variable {X Y Z U V W : Pt F} {M N : Pt F → Pt F → Prop}

/-- Keep a candidate precisely when each old zero can be continued
    through a candidate in the input relation. -/
def Update {T : Type} (K L : T → T → T) (o : T) (M : T → T → Prop) (X U : T) :=
  Candidate K L o X U ∧ ∀ Y, K X Y=o → ∃ V, M Y V ∧ K U V=o

theorem edge_swap (old : compactPoint X Y=po) : compactPoint Y X=po :=
  (zero_cell Y X).mpr (Q_symm ((zero_cell X Y).mp old))

theorem edge_live (old : compactPoint X Y=po) : X≠po :=
  fun e => not_Q_po Y (e ▸ (zero_cell X Y).mp old)

theorem step_unique (old : compactPoint X Y=po)
    (fromX : Candidate compactPoint negPoint po X U) :
    ∃ V, Candidate compactPoint negPoint po Y V ∧ compactPoint U V=po ∧
      ∀ W, Candidate compactPoint negPoint po Y W → compactPoint U W=po → V=W := by
  obtain ⟨_,a,na,sa,rfl⟩ := candidate_read.mp fromX
  obtain ⟨b,nb,sb,ab⟩ := skew_partner na sa
  have xy := (zero_cell _ _).mp old
  refine ⟨sm b Y,candidate_read.mpr ⟨edge_live (edge_swap old),b,nb,sb,rfl⟩,
    (zero_cell _ _).mpr ((skew_edge xy sb).mpr ab),?_⟩
  intro W cand out
  obtain ⟨_,c,_,sc,rfl⟩ := candidate_read.mp cand
  have ac := (skew_edge xy sc).mp ((zero_cell _ _).mp out)
  rw [mul_cancel na (ab.trans ac.symm)]

theorem greatest_step (X U : Pt F) :
    Candidate compactPoint negPoint po X U ↔
      Update compactPoint negPoint po (Candidate compactPoint negPoint po) X U := by
  refine ⟨fun c => ⟨c,?_⟩,And.left⟩
  intro Y old
  obtain ⟨V,p,q,_⟩ := step_unique old c
  exact ⟨V,p,q⟩

/-- The reverse inclusion follows from a single neighbour and uniqueness.
    Thus forward retention already gives a predecessor at every cell. -/
theorem fixed_from_forward
    (step : ∀ X U, M X U → Update compactPoint negPoint po M X U) (X U : Pt F) :
    M X U ↔ Update compactPoint negPoint po M X U := by
  refine ⟨step X U,?_⟩
  intro next
  obtain ⟨Y,xy⟩ := nbr next.1.1
  have old := (zero_cell _ _).mpr xy
  obtain ⟨V,mv,uv⟩ := next.2 Y old
  have one := step _ _ mv
  obtain ⟨W,mw,vw⟩ := one.2 X (edge_swap old)
  obtain ⟨Z,_,_,unique⟩ := step_unique (edge_swap old) one.1
  have eq := (unique W (step _ _ mw).1 vw).symm.trans (unique U next.1 (edge_swap uv))
  exact eq ▸ mw

theorem force_next
    (step : ∀ X U, M X U → Update compactPoint negPoint po M X U)
    (m : M X (sm a X)) (old : compactPoint X Y=po) (ab : a*b= -𝟙) :
    M Y (sm b Y) := by
  obtain ⟨V,mv,out⟩ := (step _ _ m).2 Y old
  obtain ⟨_,c,_,sc,rfl⟩ := candidate_read.mp (step _ _ mv).1
  have ac := (skew_edge ((zero_cell _ _).mp old) sc).mp ((zero_cell _ _).mp out)
  have na : a≠𝟘 := fun e => neg_one_ne_zero (ab.symm.trans (by rw [e,zero_mul]))
  rw [mul_cancel na (ab.trans ac.symm)]
  exact mv

#print axioms Update
#print axioms edge_swap
#print axioms edge_live
#print axioms step_unique
#print axioms greatest_step
#print axioms fixed_from_forward
#print axioms force_next
end Concise.FieldModel.SectionGlue
