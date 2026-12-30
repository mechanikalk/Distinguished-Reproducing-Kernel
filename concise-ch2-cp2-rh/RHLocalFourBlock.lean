import RHLocalFourCell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F] {x y z k : Vec F}

theorem same_h4 (nk : k ≠ zero4) :
    Same rel k x y ↔ h4 x k = h4 y k :=
  (frame_directional symmetric).symm.trans (agreement nk)

/-- Translation by the unit is reversible and reflects every live
    comparison on all four coordinates. -/
theorem slide : Slide (rel (F := F)) f4 step := by
  refine ⟨⟨fun x => ⟨_,rfl⟩,?_,?_⟩,?_⟩
  · intro y
    refine ⟨add y (scale (-𝟙) e4),?_⟩
    change y = add (add y (scale (-𝟙) e4)) e4
    have sub (a b : Pt F) : a = ad (ad a (sm (-𝟙) b)) b := by
      apply pair_eq <;> fring [ad,sm]
    exact veq (sub y.1 pe) (sub y.2 po)
  · intro k x y u v live xu yv
    have nk : k ≠ zero4 := fun eq => live (origin.mpr eq)
    change u = add x e4 at xu
    change v = add y e4 at yv
    cases xu
    cases yv
    apply Iff.trans (same_h4 nk)
    apply Iff.trans _ (same_h4 nk).symm
    rw [h4_add,h4_add]
    exact ⟨fun eq => congrArg (fun a => a + h4 e4 k) eq,ClaudeModel.add_right_cancel⟩
  intro x y xy
  have nf : (f4 : Vec F) ≠ zero4 := fun eq => origin.mpr eq _ transverse
  change y = add x e4 at xy
  cases xy
  apply (same_h4 nf).mpr
  rw [h4_add,orthogonal,add0]

theorem step_origin : step (zero4 : Vec F) e4 := by
  change (e4 : Vec F) = add zero4 e4
  have l (a : Pt F) : a = ad po a := by apply pair_eq <;> fring [ad,po]
  exact veq (l pe) (l po)

/-- Silence at any live direction is the vanishing of its comparison. -/
theorem quiet_iff (nk : k ≠ zero4) : sx_quiet rel k x ↔ h4 x k = 𝟘 := by
  have blank : Origin rel (zero4 : Vec F) := origin.mpr rfl
  constructor
  · intro quiet
    have xo : Same rel k x zero4 := fun t kt =>
      ⟨fun q => (quiet t kt q).elim,fun q => (blank t q).elim⟩
    exact ((same_h4 nk).mp xo).trans (h4_zero k)
  intro z
  have xo := (same_h4 nk).mpr (z.trans (h4_zero k).symm)
  exact fun t kt xt => blank t ((xo t kt).mp xt)

theorem reciprocal (k : Vec F) (live : ¬ Origin rel k)
    (ek : sx_quiet rel e4 k) : sx_quiet rel k e4 := by
  have nk : k ≠ zero4 := fun eq => live (origin.mpr eq)
  exact (quiet_iff nk).mpr ((h4_swap k e4).trans
    ((congrArg Fld.conj ((quiet_iff unit_live).mp ek)).trans cj0))

theorem turn_axis (j : Vec F) (ej : j = turn e4) : Contact.A rel f4 j := by
  have nf : (f4 : Vec F) ≠ zero4 := fun eq => origin.mpr eq _ transverse
  cases ej
  refine (axis nf).mpr ⟨-𝟙,?_⟩
  apply veq <;> apply pair_eq <;> fring [turn,scale,sm,e4,f4,pe,pf,po]

/-- Any compatible sum of points in the first plane remains there.
    Probe the second block of the output against itself. -/
theorem block_sum (sum : IntrinsicSum rel x y z) (cx : x.2 = po) (cy : y.2 = po) :
    z.2 = po := by
  rcases decP z.2 po with cz|nz
  · exact cz
  let t : Vec F := (po,z.2)
  have nt : t ≠ zero4 := fun eq => nz (congrArg Prod.snd eq)
  have blank : Origin rel (zero4 : Vec F) := origin.mpr rfl
  have silent (a : Vec F) (ca : a.2 = po) : Same rel t a zero4 := by
    apply (same_h4 nt).mpr
    rw [h4_zero]
    change h a.1 po + h a.2 z.2 = 𝟘
    rw [ca]
    fring [h,po]
  obtain ⟨_,probe,entry⟩ := sum
  have zo := probe.compatible (fun q => nt (origin.mp q)) (silent x cx) (silent y cy)
    entry (probe.zero blank zero4).1
  have vanish : h4 z t = 𝟘 := ((same_h4 nt).mp zo).trans (h4_zero t)
  have read : h4 z t = h z.2 z.2 := by
    change h z.1 po + h z.2 z.2 = h z.2 z.2
    fring [h,po]
  exact (norm_ne nz (read.symm.trans vanish)).elim

/-- The first plane is a proper subset containing the unit, closed
    under precisely the three operations of the generation rule. -/
theorem proper_block :
    let C := fun x : Vec F => x.2 = po
    C e4 ∧ (∀ x y, y = turn x → C x → C y) ∧
    (∀ H G, Contact.Paired rel H G → ∀ x y, H x y → C x → C y) ∧
    (∀ x y z, IntrinsicSum rel x y z → C x → C y → C z) ∧ ¬ C (po,pe) := by
  refine ⟨rfl,?_,?_,fun _ _ _ => block_sum,pe_ne⟩
  · rintro x _ rfl cx
    change x.2 = po at cx
    change (x.2.2†,-(x.2.1†)) = (po : Pt F)
    rw [cx]
    apply pair_eq <;> fring [po]
  intro H G p x y xy cx
  obtain ⟨a,act⟩ := paired_scalar p
  change x.2 = po at cx
  change y.2 = po
  rw [act x y xy]
  change sm a x.2 = po
  rw [cx]
  exact pair_eq (Fld.mul_zero _) (Fld.mul_zero _)

theorem not_generated :
    ¬ (∀ C : Vec F → Prop, C e4 →
      (∀ x y, y = turn x → C x → C y) →
      (∀ H G, Contact.Paired rel H G → ∀ x y, H x y → C x → C y) →
      (∀ x y z, IntrinsicSum rel x y z → C x → C y → C z) → ∀ x, C x) := by
  intro all
  obtain ⟨seed,move,act,plus,miss⟩ := proper_block (F := F)
  exact miss (all (fun x => x.2 = po) seed move act plus (po,pe))

#print axioms same_h4
#print axioms slide
#print axioms step_origin
#print axioms quiet_iff
#print axioms reciprocal
#print axioms turn_axis
#print axioms block_sum
#print axioms proper_block
#print axioms not_generated

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Double
