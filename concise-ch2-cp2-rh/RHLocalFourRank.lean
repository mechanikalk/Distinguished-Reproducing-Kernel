import RHLocalFourLine
set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F]

/-- A nonzero perpendicular exists in either plane, including when
    the given block is zero. -/
theorem silent_block (x : Pt F) : ∃ u : Pt F, u ≠ po ∧ h u x = 𝟘 := by
  rcases decP x po with z|nz
  · cases z
    exact ⟨pe,pe_ne,by fring [h,pe,po]⟩
  exact ⟨perp x,perp_ne nz,by fring [h,perp]⟩

/-- The two block perpendiculars already annihilate the first
    reading. Scale them to cancel the second reading. -/
theorem missed_pair (e f : Vec F) :
    ∃ x : Vec F, x ≠ zero4 ∧ h4 x e = 𝟘 ∧ h4 x f = 𝟘 := by
  obtain ⟨u,nu,ue⟩ := silent_block e.1
  obtain ⟨v,nv,ve⟩ := silent_block e.2
  rcases Fld.dec (h u f.1) 𝟘 with uf|uf
  · refine ⟨(u,po),fun eq => nu (congrArg Prod.fst eq),?_,?_⟩
    · change h u e.1 + h po e.2 = 𝟘
      rw [ue,h_po,add0]
    change h u f.1 + h po f.2 = 𝟘
    rw [uf,h_po,add0]
  refine ⟨(sm (-(h v f.2)) u,sm (h u f.1) v),?_,?_,?_⟩
  · intro eq
    have z : h (sm (h u f.1) v) v = h po v :=
      congrArg (fun x : Vec F => h x.2 v) eq
    rw [h_sm_left,h_po] at z
    exact mul_ne uf (norm_ne nv) z
  · change h (sm (-(h v f.2)) u) e.1 + h (sm (h u f.1) v) e.2 = 𝟘
    rw [h_sm_left,h_sm_left,ue,ve,Fld.mul_zero,Fld.mul_zero,add0]
  change h (sm (-(h v f.2)) u) f.1 + h (sm (h u f.1) v) f.2 = 𝟘
  rw [h_sm_left,h_sm_left]
  fring

/-- Every pair of live directions misses an entire nonzero row.
    The obstruction is independent of the choice of marks. -/
theorem no_pair_separates (e f : Vec F) (ne : ¬ Origin rel e) (nf : ¬ Origin rel f) :
    ¬ (∀ x y, Contact.Agree rel e x y → Contact.Agree rel f x y → Contact.Row rel x y) := by
  intro both
  obtain ⟨x,nx,xe,xf⟩ := missed_pair e f
  have ee : e ≠ zero4 := fun eq => ne (origin.mpr eq)
  have ff : f ≠ zero4 := fun eq => nf (origin.mpr eq)
  exact nx (row_iff.mp (both x zero4
    ((agreement ee).mpr (xe.trans (h4_zero e).symm))
    ((agreement ff).mpr (xf.trans (h4_zero f).symm))))

#print axioms silent_block
#print axioms missed_pair
#print axioms no_pair_separates

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
