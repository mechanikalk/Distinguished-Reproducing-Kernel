import RHLocalFourPair
import RHLocalFourRank
import RHLocalFourFrame
import RHLocalFibre
import RHReadingSplit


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

theorem unit_live : (e4 : Vec F) ≠ zero4 := fun h => origin.mpr h e4 loop

/-- Actual readings with exactly the required output name. The
    detection test is a scaled copy of the original contact. -/
theorem read_at (x y : Vec F) (a : F) (eq : h4 x y = a†) :
    RawRead rel e4 x y (scale a e4) := by
  refine ⟨(axis unit_live).mpr ⟨a,rfl⟩,match_iff.mpr ?_,?_⟩
  · rw [h4_scale_right,show h4 (e4 : Vec F) e4 = 𝟙 from loop,mul1,eq]
  rcases Fld.dec a 𝟘 with z|nz
  · cases z
    exact .inl (origin.mpr (scale_zero _))
  have na := cj_ne nz
  refine .inr ⟨_,_,scale (Fld.inv a†) x,paired_scale (inv_live na),rfl,?_⟩
  unfold rel
  rw [h4_scale,eq,mulC,mulI na]

/-- Start with a square root of a reference value. The two orders
    of one cell give opposite readings whose return is that value. -/
theorem exact_return (roots : ∀ a : F, ∃ b, b*b = a) : WholeReading (rel (F := F)) e4 := by
  apply (raw_whole symmetric loop).mpr
  refine ⟨(raw_reproduce symmetric loop).mpr ?_,fun x y =>
    ⟨_,read_at x y (h4 x y)† (cjJ _).symm⟩⟩
  intro z
  refine ⟨?_,fun ⟨_,_,_,_,_,_,r⟩ => r.1⟩
  intro ez
  obtain ⟨a,rfl⟩ := (axis unit_live).mp ez
  obtain ⟨b,rfl⟩ := roots a
  have one : h4 (e4 : Vec F) e4 = 𝟙 := loop
  refine ⟨e4,scale b e4,scale b e4,scale b† e4,
    read_at _ _ _ ?_,read_at _ _ _ ?_,read_at _ _ _ ?_⟩
  · rw [h4_scale_right,one,mul1]
  · rw [h4_scale,one,mul1,cjJ]
  rw [h4_scale,h4_scale_right,one,mul1,cjM]

theorem skew_root {i : F} (sq : i * i = -𝟙) : i† = -i := by
  have sq' : i† * i† = -𝟙 :=
    (cjM _ _).symm.trans ((congrArg Fld.conj sq).trans (by fring))
  have ne : i† + -i ≠ 𝟘 := by
    intro z
    have h : i† = i := (neg_unique ((addC _ _).trans z)).trans (by fring)
    have fail : i * i† + 𝟙 * (𝟙 : F)† = 𝟘 := by rw [h,sq]; fring
    exact Fld.one_ne_zero (Fld.aniso _ _ fail).2
  have prod : (i† + -i) * (i + i†) = 𝟘 := by
    have factor : (i† + -i) * (i + i†) = i† * i† + -(i * i) := by fring
    rw [factor,sq',sq,addN]
  exact neg_unique (ClaudeModel.mul_cancel ne (prod.trans (Fld.mul_zero _).symm))

/-- No change of marks gives the two-direction reconstruction. -/
theorem no_frame (e : Vec F) : ¬ DirectionTests rel e := by
  rintro ⟨sym,loop,run,_,_,_,f,_,tr,fe,ej,jj,quiet,both,_⟩
  have off : ¬ ∀ y, Contact.A rel e y := fun all => quiet f e fe e (all f) loop
  have rot := contact_perp sym loop off run tr ej jj quiet
  exact no_pair_separates e f (fun z => z e loop)
    (fun z => (rot.1.origin fe).mp z e loop) both

#print axioms unit_live
#print axioms read_at
#print axioms exact_return
#print axioms skew_root
#print axioms no_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
