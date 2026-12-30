import RHLocalFourReturn
import RHLocalUnit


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

theorem corner : rel (add (e4 : Vec F) f4) e4 ∧ rel (add (e4 : Vec F) f4) f4 := by
  constructor <;> unfold rel <;> fring [add,ad,h4,h,e4,f4,pe,pf,po]

/-- The change is always available. It is exactly translation by
    the one marked vector, carried out on the entire four-space. -/
theorem completes (x : Vec F) :
    LocalAnchor rel e4 f4 (add e4 f4) x (add x e4) := by
  have nf : (f4 : Vec F) ≠ zero4 := fun z => origin.mpr z _ transverse
  have nd : add (e4 : Vec F) f4 ≠ zero4 := fun z => origin.mpr z _ corner.1
  let r := h4 x e4
  let a := scale r (e4 : Vec F)
  let b := scale r (f4 : Vec F)
  let c := add e4 b
  let u := scale (𝟙+r) (e4 : Vec F)
  have ee : h4 (e4 : Vec F) e4 = 𝟙 := loop
  have fe : h4 (f4 : Vec F) e4 = 𝟘 := (h4_swap e4 f4).trans ((congrArg Fld.conj orthogonal).trans cj0)
  have ed : h4 (e4 : Vec F) (add e4 f4) = 𝟙 := symmetric _ _ corner.1
  have fd : h4 (f4 : Vec F) (add e4 f4) = 𝟙 := symmetric _ _ corner.2
  refine ⟨(agreement nf).mpr ?_,a,b,c,u,(axis unit_live).mpr ⟨_,rfl⟩,
    (agreement unit_live).mpr ?_,(axis nf).mpr ⟨_,rfl⟩,(agreement nd).mpr ?_,?_,
    (agreement nf).mpr ?_,(axis unit_live).mpr ⟨_,rfl⟩,(agreement nd).mpr ?_,
    (agreement unit_live).mpr ?_⟩
  · rw [h4_add,orthogonal,add0]
  · unfold a
    rw [h4_scale,ee,mul1]
  · unfold a b
    rw [h4_scale,h4_scale,ed,fd]
  · unfold rel c b
    rw [h4_add,h4_scale,fe,mul_zero,add0,ee]
  · unfold c
    rw [h4_add,orthogonal,zero_add]
  · unfold u c b
    rw [h4_add,h4_scale,h4_scale,ed,fd,mul1,mul1]
  · unfold u
    rw [h4_add,h4_scale,ee,mul1,addC]

/-- At the blank, the same local comparisons permit two distinct
    answers. One has a contact with a third direction and one does not. -/
theorem two_outputs :
    let d := add (e4 : Vec F) f4
    let z : Vec F := (pe,pe)
    let t : Vec F := (po,pe)
    LocalAnchor rel e4 f4 d zero4 e4 ∧ LocalAnchor rel e4 f4 d zero4 z ∧
    rel z t ∧ ¬ rel e4 t ∧ ¬ Contact.Row rel z e4 := by
  have nf : (f4 : Vec F) ≠ zero4 := fun z => origin.mpr z _ transverse
  have ze : rel ((pe,pe) : Vec F) e4 := by unfold rel; fring [h4,h,e4,pe,po]
  have zf : Contact.Agree rel f4 ((pe,pe) : Vec F) e4 :=
    (agreement nf).mpr (by fring [h4,h,f4,e4,pf,pe,po])
  have hit : rel ((pe,pe) : Vec F) (po,pe) := by unfold rel; fring [h4,h,pe,po]
  have miss : ¬ rel (e4 : Vec F) (po,pe) := fun q => Fld.one_ne_zero
    ((show h4 (e4 : Vec F) (po,pe) = 𝟙 from q).symm.trans (by fring [h4,h,pe,po,e4]))
  exact ⟨local_origin symmetric loop (origin.mpr rfl) rotation across,
    local_at_blank symmetric loop (origin.mpr rfl) rotation across ze zf,hit,miss,
    fun row => miss ((row _).mp hit)⟩

theorem incompatible : ¬ ContactForward (rel (F := F)) f4 (LocalStep rel e4 f4) := by
  intro m
  obtain ⟨a,b,_,_,ne⟩ := two_outputs (F:=F)
  exact ne (local_deterministic symmetric m
    ⟨_,corner.1,corner.2,b⟩ ⟨_,corner.1,corner.2,a⟩)

#print axioms corner
#print axioms completes
#print axioms two_outputs
#print axioms incompatible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
