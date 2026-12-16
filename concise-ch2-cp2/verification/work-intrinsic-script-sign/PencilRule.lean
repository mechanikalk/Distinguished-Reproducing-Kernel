import PencilPath
import PencilAngular
import PencilLive

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {A : (Pt F → F) → F} {B : (P3 F → F) → F}

/-- The only return test in addition to ordinary chart reproduction is
    that one old zero survives the squared reading without cancellation. -/
theorem pencil_rule (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) :
    slice A (fun z => across z*(across z)†) = 𝟘 ↔
    ∃ i : F, i*i = -𝟙 ∧ i† = -i ∧ CycleForms.Compatible (sm i) ∧
      ∀ f : F → F, slice A f = f 𝟙 + f (-𝟙) + f i + f (-i) := by
  constructor
  · intro ret
    obtain ⟨S,M,p,e,live⟩ := slice_live pos law
    have pow (z : F) (sz : S z) : (z*z)*(z*z) = 𝟙 :=
      (across_iff z).mp (live across ((e _).trans ret) z sz)
    obtain ⟨m0,m1,m2⟩ := slice_moments pos law
    obtain ⟨ang,u⟩ := fourth_angular p pow ((e _).trans m0)
      ((e _).trans m1) ((e _).trans m2)
    have common (z : F) (sz : S z) : (z*z)*(z*z) = (𝟙*𝟙)*(𝟙*𝟙) :=
      (pow z sz).trans (by xring)
    have sx := (full p ang u common 𝟙).mpr rfl
    obtain ⟨i,si,sq,sk⟩ := relative p ang u sx common
    rw [cj1,mul1] at sq sk
    have good := (CycleForms.exact_iff (sm i)).mpr ⟨i,sq,sk,fun _ => rfl⟩
    refine ⟨i,sq,sk,good,?_⟩
    intro f
    exact (e f).symm.trans (whole_average p ang u sx si (by rw [mul1,sq]) common f)
  rintro ⟨i,sq,sk,_,all⟩
  have one := (across_iff (𝟙 : F)).mpr (by xring)
  have neg := (across_iff (-𝟙 : F)).mpr (by xring)
  have a := (across_iff i).mpr (by rw [sq]; xring)
  have b := (across_iff (-i)).mpr (by rw [show -i * -i = i*i by xring,sq]; xring)
  rw [all]
  rw [one,neg,a,b]
  xring

theorem pencil_angular (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A)
    (ret : slice A (fun z => across z*(across z)†) = 𝟘) :
    Angular (slice A) ∧ slice A across = 𝟘 := by
  obtain ⟨i,sq,sk,_,all⟩ := (pencil_rule pos law).mp ret
  have ang : Angular (slice A) := by
    intro r s u v
    rw [all]
    rw [cj1,cneg,cjN,addA,addA]
    exact ClaudeModel.ph3 sq sk r s u v
  refine ⟨ang,?_⟩
  obtain ⟨S,M,p,e,live⟩ := slice_live pos law
  have eq := live across ((e _).trans ret)
  have h := agree p across (fun _ => 𝟘) eq
  rw [←e across,h,(moments p (uniform_transfer ang e)).1,zero_mul]

#print axioms pencil_rule
#print axioms pencil_angular
end Concise.FieldModel.AngularRead
