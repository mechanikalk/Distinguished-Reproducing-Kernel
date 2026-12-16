import GlueUniqueness
import GlueHistory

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

/-- Starting with any retained cell, recover a globally defined
    transformation. It preserves every old label and reruns its
    whole graph inside the same relation. -/
theorem full_transport (carry : ∀ X U, M X U → Reuse compactPoint negPoint po M X U) (cell : M X U) :
    ∃ d : Pt F → Pt F, d X=U ∧ (∀ Y, Y≠po → M Y (d Y)) ∧
      (∀ Y, ∃ Z, d Z=Y) ∧ (∀ Y, d (d Y)=sm (-𝟙) Y) ∧
      (∀ Y Z, compactPoint (d Y) (d Z)=compactPoint Y Z ∧
        negPoint (d Y) (d Z)=negPoint Y Z) ∧
      (∀ v w z, compact (d v) (boost w z) = boost v (compact (d w) z)) ∧
      (∀ v w z, compact (d v) (compact (d w) z) = act (-𝟙) (boost v (boost w z))) ∧
      ∃ J : P3 F → P3 F, (∀ z, J (J z) = act (-𝟙) z) ∧
        (∀ v z, J (boost v z) = boost v (J z)) ∧
        (∀ v z, compact (d v) z = J (boost v z)) ∧
        (∀ z w, hh (J z) w = -(hh z (J w))) := by
  obtain ⟨a,sq,sk,e,good,all⟩ := reuse_turn carry cell
  refine ⟨sm a,e.symm,all,?_,?_,paired_tables sk sq,shift sk,sign sq sk,central_operator _ good⟩
  · intro Y
    have prod : a * -a=𝟙 := by rw [mul_neg,sq,neg_neg]
    exact ⟨sm (-a) Y,pair_eq (by dsimp only [sm]; rw [←mulA,prod,one_mul]) (by dsimp only [sm]; rw [←mulA,prod,one_mul])⟩
  intro Y
  exact pair_eq (by dsimp only [sm]; rw [←mulA,sq]) (by dsimp only [sm]; rw [←mulA,sq])

theorem recurrent_iff_reply (F : Type) [Fld F] :
    (∃ X U : Pt F, Recurrent compactPoint negPoint po X U) ↔ Replies (𝟙 : F) := by
  constructor
  · rintro ⟨_,_,r⟩
    obtain ⟨_,a,sq,sk,_⟩ := recurrent_read.mp r
    exact (unit_reply F).mpr ((RankTest.model_centre F).mpr ⟨a,sq,sk⟩)
  intro r
  obtain ⟨a,sq,sk⟩ := (RankTest.model_centre F).mp ((unit_reply F).mp r)
  exact ⟨pe,_,recurrent_read.mpr ⟨pe_ne,a,sq,sk,rfl⟩⟩

theorem recurrent_iff_thermal (F : Type) [Fld F] :
    (∃ X U : Pt F, Recurrent compactPoint negPoint po X U) ↔
    ∃ M : Pt F → Pt F → Prop, (∃ X U, M X U) ∧
      (∀ X U, M X U ↔ Update compactPoint negPoint po M X U) ∧
      ∃ Z, Z≠po ∧ ∀ W, M Z W →
        History.Visible (Entries (compactPoint (F:=F))) pe pf (compactPoint Z Z) W := by
  constructor
  · intro h
    have step := reuse_update (M:=Recurrent (compactPoint (F:=F)) negPoint po)
      (fun _ _ => (recurrent_fixed _ _).mp)
    exact ⟨_,h,fixed_from_forward step,pe,pe_ne,(old_scale_iff step pe_ne).mpr
      (fun _ _ => (recurrent_fixed _ _).mp)⟩
  rintro ⟨M,⟨X,U,m⟩,fix,Z,nz,keep⟩
  exact ⟨X,U,M,(old_scale_iff (fun _ _ => (fix _ _).mp) nz).mp keep,m⟩

/-- A relation that retains individual links is fixed under the
    three-point rule iff the diagonal of every image in that relation
    is preserved at one live input. -/
theorem restricted_fixed_iff (step : ∀ X U, M X U → Update compactPoint negPoint po M X U) (nz : Z≠po) :
    (∀ X U, M X U ↔ Reuse compactPoint negPoint po M X U) ↔
    (∀ W, M Z W → compactPoint W W=compactPoint Z Z) := by
  constructor
  · intro fix W m
    exact (recurrent_diagonal.mp ⟨M,fun _ _ => (fix _ _).mp,m⟩).2
  intro same
  apply reuse_fixed
  apply (old_scale_iff step nz).mp
  intro W m
  rw [←same W m]
  exact visible_self W

#print axioms full_transport
#print axioms recurrent_iff_reply
#print axioms recurrent_iff_thermal
#print axioms restricted_fixed_iff
end Concise.FieldModel.SectionGlue
