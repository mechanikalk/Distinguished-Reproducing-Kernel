import RHReadingSplitPlane
import RHRepeatSupply

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Split
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F]

/-- This rotation preserves the bilinear table and sends each input
    perpendicular to its original direction. -/
def quarter (x y : Pt F) := y = (x.2,-x.1)

theorem rotation : hs_perp_motion (bilinear (F := F)) quarter := by
  refine ⟨⟨fun x => ⟨_,rfl⟩,
    fun u => ⟨(-u.2,u.1),pair_eq rfl (by fring)⟩,?_⟩,?_⟩
  · intro x y u v xu yv
    change u = (x.2,-x.1) at xu
    change v = (y.2,-y.1) at yv
    cases xu
    cases yv
    have eq : x.2 * y.2 + -x.1 * -y.1 = x.1 * y.1 + x.2 * y.2 := by fring
    exact ⟨fun p => eq.trans p,fun p => eq.symm.trans p⟩
  intro x u xu y yx hit
  change u = (x.2,-x.1) at xu
  cases xu
  have eq : y.1 * x.2 + y.2 * -x.1 = det y x := by fring [det]
  exact Fld.one_ne_zero ((show y.1 * x.2 + y.2 * -x.1 = 𝟙 from hit).symm.trans
    (eq.trans (radial_det (aligned.mp yx))))

theorem across : quarter (pf : Pt F) pe := pair_eq rfl Fld.neg_zero.symm

theorem transverse : ¬ ∀ y, Contact.A bilinear (pe : Pt F) y :=
  fun all => rotation.2 pf pe across pe (frame_direction.mp (all pf)) loop

def shift (x y : Pt F) := y = ad x pe

theorem shift_blank : shift (po : Pt F) pe :=
  pair_eq (by fring [ad,po,pe]) (by fring [ad,po,pe])

theorem slide : Slide (bilinear (F := F)) pf shift := by
  refine ⟨⟨fun x => ⟨_,rfl⟩,
    fun y => ⟨(y.1 + -𝟙,y.2),pair_eq (by fring [ad,pe]) (by fring [ad,pe])⟩,?_⟩,?_⟩
  · intro k x y u v nk xu yv
    have live : k ≠ po := fun eq => nk (origin.mpr eq)
    change u = ad x pe at xu
    change v = ad y pe at yv
    cases xu
    cases yv
    apply Iff.trans (agreement live)
    apply Iff.trans _ (agreement live).symm
    have step (t : Pt F) : h (reflection (ad t pe)) k =
        h (reflection t) k + h (reflection pe) k := by fring [h,reflection,ad]
    rw [step,step]
    exact ⟨fun eq => congrArg (fun a => a + h (reflection pe) k) eq,
      ClaudeModel.add_right_cancel⟩
  intro x y move
  change y = ad x pe at move
  cases move
  exact (frame_directional symmetric).mp (second.mpr (by fring [ad,pe]))

theorem forward : ∃ M y, ContactForward (bilinear (F := F)) pf M ∧ M pf y ∧ bilinear y pe := by
  refine ⟨shift,ad pf pe,⟨slide.toParallel.total,
    fun nk xu yv => (slide.toParallel.compare nk xu yv).mp,slide.along⟩,rfl,?_⟩
  unfold bilinear
  fring [ad,pf,pe]

theorem motion {c : F} (nz : c ≠ 𝟘) :
    LineMotion bilinear (fun x y : Pt F => y = sm c x) := by
  have m := hs_model_motion nz
  refine ⟨m.1,m.2.1,?_⟩
  intro x y xy k
  exact ⟨fun a => aligned.mpr (hs_model_radial ((m.2.2 xy k).mp (rw_align (aligned.mp a)))),
    fun a => aligned.mpr (hs_model_radial ((m.2.2 xy k).mpr (rw_align (aligned.mp a))))⟩

/-- The opposite leg uses the inverse multiplier, with no conjugation. -/
theorem pair {c : F} (nz : c ≠ 𝟘) :
    sc_pair bilinear (fun x y : Pt F => y = sm c x)
      (fun x y : Pt F => y = sm (Fld.inv c) x) := by
  have live : Fld.inv c ≠ 𝟘 := by
    intro z
    have eq := congrArg (fun b => c * b) z
    exact Fld.one_ne_zero ((mulI nz).symm.trans (eq.trans (Fld.mul_zero c)))
  refine ⟨motion nz,motion live,?_⟩
  intro x y u v xu yv
  cases xu
  cases yv
  have eq : (sm c x).1 * (sm (Fld.inv c) y).1 + (sm c x).2 * (sm (Fld.inv c) y).2 =
      Fld.inv c * (c * (x.1 * y.1 + x.2 * y.2)) := by fring [sm]
  have keep := eq.trans (inv_cancel (mulI nz) _)
  exact ⟨fun hit => keep.trans hit,fun hit => keep.symm.trans hit⟩

theorem interchange :
    ∃ x H G, ¬ SameRow bilinear (pe : Pt F) x ∧ sc_pair bilinear H G ∧ H pe x ∧ H x pe := by
  refine ⟨sm (-𝟙) pe,_,_,?_,pair neg_one_ne_zero,rfl,
    pair_eq (by fring [sm,pe]) (by fring [sm,pe])⟩
  intro same
  have eq : (𝟙 : F) = -𝟙 * 𝟙 := congrArg Prod.fst (injective same)
  exact one_ne_neg_one (eq.trans (mul1 _))

theorem close (roots : ∀ a : F, ∃ b : F, b * b = a) :
    hs_axis_closure (bilinear (F := F)) pe := by
  apply hs_roots_close symmetric
  intro x ex
  obtain ⟨a,xa⟩ := (FieldModel.model_axis_iff x).mp (aligned.mp ex)
  cases xa
  obtain ⟨b,sq⟩ := roots a
  cases sq
  rcases Fld.dec b 𝟘 with z|nz
  · cases z
    exact .inl (origin.mpr (pair_eq (by fring [po]) rfl))
  exact .inr ⟨_,_,sm b pe,pair nz,rfl,pair_eq (by fring [sm,pe]) (by fring [sm,pe])⟩

#print axioms quarter
#print axioms rotation
#print axioms across
#print axioms transverse
#print axioms shift
#print axioms shift_blank
#print axioms slide
#print axioms forward
#print axioms motion
#print axioms pair
#print axioms interchange
#print axioms close
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Split
