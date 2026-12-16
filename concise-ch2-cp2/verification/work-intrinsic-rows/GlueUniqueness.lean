import GlueFixed
import GlueSymmetry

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

theorem recurrent_invariant (g : Pt F → Pt F) (onto : ∀ Z, ∃ W, g W=Z)
    (sym : (∀ x y, compactPoint (g x) (g y)=compactPoint x y ∧
          negPoint (g x) (g y)=negPoint x y) ∨
      (∀ x y, compactPoint (g x) (g y)=compactPoint y x ∧
          negPoint (g x) (g y)=negPoint y x))
    (cell : Recurrent compactPoint negPoint po X U) :
    Recurrent compactPoint negPoint po (g X) (g U) := by
  obtain ⟨c,e⟩ := recurrent_diagonal.mp cell
  have diag (P : Pt F) : compactPoint (g P) (g P)=compactPoint P P :=
    sym.elim (fun k => (k P P).1) (fun k => (k P P).1)
  exact recurrent_diagonal.mpr
    ⟨candidate_invariant onto sym c,(diag U).trans (e.trans (diag X).symm)⟩

theorem opposite_branch (sk : a† = -a) (sq : a*a = -𝟙) :
    (-a)† = - -a ∧ -a * -a = -𝟙 ∧ a≠ -a := by
  have na : a≠𝟘 := fun z => neg_one_ne_zero (sq.symm.trans (by rw [z,zero_mul]))
  refine ⟨by rw [cjN,sk],by rw [neg_mul,mul_neg,neg_neg,sq],?_⟩
  intro e
  exact one_ne_neg_one (mul_cancel na (by rw [mul1,mul_neg,mul1]; exact e))

/-- An active row has exactly two orientations as soon as any row
    survives. Both can be generated from either one scalar. -/
theorem two_orientations (sq : a*a = -𝟙) (nx : X≠po) :
    sm a X ≠ sm (-a) X ∧
      ∀ U, Recurrent compactPoint negPoint po X U ↔ U=sm a X ∨ U=sm (-a) X := by
  have sk := forced_skew sq
  obtain ⟨nk,ns,diff⟩ := opposite_branch sk sq
  refine ⟨fun e => diff (scalar_on_live nx e),?_⟩
  intro U
  constructor
  · intro m
    obtain ⟨_,b,sb,_,rfl⟩ := recurrent_read.mp m
    exact (SixPhase.square_cases (sb.trans sq.symm)).elim
      (fun e => .inl (congrArg (fun c => sm c X) e))
      (fun e => .inr (congrArg (fun c => sm c X) e))
  intro e
  exact e.elim (fun h => recurrent_read.mpr ⟨nx,a,sq,sk,h⟩)
    (fun h => recurrent_read.mpr ⟨nx,-a,ns,nk,h⟩)

/-- At the first mark conjugation exchanges the two orientations.
    Closure under that reversal is enough to recover the whole relation. -/
theorem reversed_unique (carry : ∀ X U, M X U → Reuse compactPoint negPoint po M X U)
    (rev : ∀ U, M pe U → M pe (U.1†,U.2†)) (cell : M X U) :
    ∀ Y V, M Y V ↔ Recurrent compactPoint negPoint po Y V := by
  obtain ⟨a,sq,sk,_,_,all⟩ := reuse_turn carry cell
  have mark : M pe (sm (-a) pe) := by
    have e : (((sm a pe).1)†,((sm a pe).2)†) = sm (-a) pe := by
      unfold sm pe
      dsimp only
      rw [cjM,cjM,cj0,cj1,sk]
    exact e ▸ rev _ (all _ pe_ne)
  intro Y V
  refine ⟨fun h => ⟨M,carry,h⟩,?_⟩
  intro m
  have ny := (recurrent_read.mp m).1
  rcases (two_orientations sq ny).2 V |>.mp m with rfl|rfl
  · exact all _ ny
  exact (transfer_mark (reuse_update carry) (opposite_branch sk sq).2.1 ny).mp mark

theorem invariant_unique (carry : ∀ X U, M X U → Reuse compactPoint negPoint po M X U)
    (inv : ∀ g : Pt F → Pt F, (∀ Z, ∃ W, g W=Z) →
      ((∀ x y, compactPoint (g x) (g y)=compactPoint x y ∧
          negPoint (g x) (g y)=negPoint x y) ∨
       (∀ x y, compactPoint (g x) (g y)=compactPoint y x ∧
          negPoint (g x) (g y)=negPoint y x)) → ∀ x u, M x u → M (g x) (g u)) (cell : M X U) :
    ∀ Y V, M Y V ↔ Recurrent compactPoint negPoint po Y V := by
  refine reversed_unique carry ?_ cell
  intro V v
  obtain ⟨onto,rev⟩ := conjugate_tables F
  have next := inv (fun x => (x.1†,x.2†)) onto (.inr rev) pe V v
  change M ((𝟙 : F)†,(𝟘 : F)†) _ at next
  rw [cj1,cj0] at next
  exact next

#print axioms recurrent_invariant
#print axioms opposite_branch
#print axioms two_orientations
#print axioms reversed_unique
#print axioms invariant_unique
end Concise.FieldModel.SectionGlue
