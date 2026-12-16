import GlueSigned
import GluePropagation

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

/-- The two returned labels are compared again in the negative table.
    The other test uses only the common zero sets of the compact rows. -/
def Candidate {T : Type} (K L : T → T → T) (o X U : T) :=
  X ≠ o ∧ U ≠ o ∧ NativeIncidencePlane.Radial (fun x y => K x y=o) X U ∧
  L (K U X) (L U X)=o

theorem radial_cell :
    NativeIncidencePlane.Radial (fun x y => compactPoint x y=po) X U ↔
      NativeIncidencePlane.Radial Q X U := by
  constructor
  · rintro (e|ne)
    · exact .inl e
    exact .inr fun ⟨z,x,u⟩ => ne ⟨z,(zero_cell _ _).mpr x,(zero_cell _ _).mpr u⟩
  rintro (e|ne)
  · exact .inl e
  exact .inr fun ⟨z,x,u⟩ => ne ⟨z,(zero_cell _ _).mp x,(zero_cell _ _).mp u⟩

theorem sm_live (nx : X ≠ po) (na : a ≠ 𝟘) : sm a X ≠ po := by
  intro e
  have z : sm (𝟘 : F) X=po := pair_eq (zero_mul _) (zero_mul _)
  exact na (scalar_on_live nx (e.trans z.symm))

theorem candidate_read :
    Candidate compactPoint negPoint po X U ↔
    X ≠ po ∧ ∃ a : F, a ≠ 𝟘 ∧ a† = -a ∧ U=sm a X := by
  constructor
  · rintro ⟨nx,nu,rad,hit⟩
    obtain ⟨a,rfl⟩ := dep nx (radial_det (radial_cell.mp rad))
    have na : a≠𝟘 := fun e => nu (by rw [e]; exact pair_eq (zero_mul _) (zero_mul _))
    exact ⟨nx,a,na,(pole_on_ray nx).mp hit,rfl⟩
  rintro ⟨nx,a,na,sk,rfl⟩
  exact ⟨nx,sm_live nx na,radial_cell.mpr (radial_sm _ _),(pole_on_ray nx).mpr sk⟩

theorem candidate_iff_self (nx : X≠po) (nu : U≠po) :
    Candidate compactPoint negPoint po X U ↔
    (compact U (boost X (𝟘,X))).2 = (boost X (compact U (𝟘,X))).2 := by
  refine candidate_read.trans ((Iff.intro ?_ ?_).trans (self_probe nx).symm)
  · rintro ⟨_,a,_,sk,e⟩
    exact ⟨a,sk,e⟩
  rintro ⟨a,sk,rfl⟩
  exact ⟨nx,a,fun e => nu (by rw [e]; exact pair_eq (zero_mul _) (zero_mul _)),sk,rfl⟩

theorem skew_partner (na : a≠𝟘) (sk : a† = -a) :
    ∃ b : F, b≠𝟘 ∧ b† = -b ∧ a*b = -𝟙 := by
  let b := -(Fld.inv a)
  have eq : a*b= -𝟙 := by unfold b; rw [mul_neg,mulI na]
  refine ⟨b,fun e => neg_one_ne_zero (eq.symm.trans (by rw [e,mul_zero])),?_,eq⟩
  have k := congrArg (fun z : F => z†) eq
  dsimp only at k
  rw [cjM,sk,neg_mul,cjN 𝟙,cj1] at k
  apply mul_cancel na
  rw [neg_inj k,mul_neg,eq,neg_neg]

theorem candidate_supply (rep : Reproducing F) :
    ∀ X : Pt F, X ≠ po → ∃ U, Candidate compactPoint negPoint po X U := by
  obtain ⟨v,k,sk,norm⟩ := skew_diagonal rep
  have nk : k≠𝟘 := fun e => diag_live v (norm.symm.trans (by rw [e,zero_mul]))
  exact fun _ nx => ⟨_,candidate_read.mpr ⟨nx,k,nk,sk,rfl⟩⟩

#print axioms Candidate
#print axioms radial_cell
#print axioms sm_live
#print axioms candidate_read
#print axioms candidate_iff_self
#print axioms skew_partner
#print axioms candidate_supply
end Concise.FieldModel.SectionGlue
