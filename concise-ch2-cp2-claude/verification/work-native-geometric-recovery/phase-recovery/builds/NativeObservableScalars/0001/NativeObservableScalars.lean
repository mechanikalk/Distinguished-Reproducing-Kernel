import NativeJointSelection

/-! Select scalar operators among *all* point maps by their joint behavior on
actual admitted returns and the projections of the same entering anchors.
There is no additive, linear, continuity, generation or inverse hypothesis. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeSelection
open NativeCompletedScalarAlgebra
open NativeCompletedPointGeometry (Point PhaseUnit pointAdd pointNeg origin pairing)
open NativeCompletedCompanionScalars (scalarAction scalarAction_faithful)
open NativeCompletedPhaseCoverage (unit_phase_generates_scalar)

def RespectsReturn (F : Point → Point) : Prop :=
  ∀ u v : Vec 2, Joint u v → ∀ x, F (action u v x)=action u v (F x)

def RespectsFeet (F : Point → Point) : Prop :=
  ∀ u v : Vec 2, Joint u v → ∀ x y, Foot (point u) x y → Foot (point u) (F x) (F y)

def Observable (F : Point → Point) : Prop := RespectsReturn F ∧ RespectsFeet F

theorem respects_feet_iff (F : Point → Point) : RespectsFeet F ↔
    ∀ u v : Vec 2, Joint u v → ∀ x, F (project (point u) x)=project (point u) (F x) := by
  constructor
  · intro h u v hJ x
    have hu := (overlap_pairing u u).symm.trans (hJ true).1
    exact (foot_iff _ _ _ hu).mp (h u v hJ x _ ((foot_iff _ _ _ hu).mpr rfl))
  · intro h u v hJ x y hy
    have hu := (overlap_pairing u u).symm.trans (hJ true).1
    rw [(foot_iff _ _ _ hu).mp hy]
    exact (foot_iff _ _ _ hu).mpr (h u v hJ x)

theorem scalar_observable (a : Scalar) : Observable (scalarAction a) := by
  constructor
  · intro u v _ x
    have hv : vector (scalarAction a x)=smul a (vector x) := vec_ext _ _ rfl rfl
    rw [action,action,hv,generator_smul]
    rfl
  · apply (respects_feet_iff _).mpr
    intro u v _ x
    apply Prod.ext <;> simp only [scalarAction,project,pairing] <;> grind

def component (F : Point → Point) (t : Scalar) : Scalar := (F (t,0)).1

variable {F : Point → Point}

theorem component_fst (h : Observable F) (x : Point) : (F x).1=component F x.1 := by
  have he := (respects_feet_iff _).mp h.2 anchor (transverse 1)
    (fun s => selected_axis s 1 NativeCompletedPointGeometry.one_phase_unit) x
  rw [project_axis,project_axis] at he
  exact (congrArg Prod.fst he).symm

theorem component_snd (h : Observable F) (x : Point) : (F x).2=component F x.2 := by
  have he := h.1 anchor (transverse 1)
    (fun s => selected_axis s 1 NativeCompletedPointGeometry.one_phase_unit) x
  rw [axis_action,axis_action,star_one,show x.2*1=x.2 by grind] at he
  have hr := component_fst h (x.2,-(x.1*1))
  rw [he] at hr
  change (F x).2*1=component F x.2 at hr
  grind

theorem component_phase (h : Observable F) (d : Scalar) (hd : PhaseUnit d) (x : Scalar) :
    component F (x*d)=component F x*d := by
  have hs : PhaseUnit (star d) := by
    have he : star d*d=1 := hd
    change star (star d)*star d=1
    rw [star_involutive]; grind
  have he := h.1 anchor (transverse (star d)) (fun s => selected_axis s _ hs) (0,x)
  rw [axis_action,axis_action,star_involutive,component_snd h] at he
  exact (component_fst h _).symm.trans (congrArg Prod.fst he)

theorem component_midpoint (h : Observable F) (x y : Scalar) :
    component F ((x+y)*(2 : Scalar)⁻¹)=(component F x+component F y)*(2 : Scalar)⁻¹ := by
  have he := (respects_feet_iff _).mp h.2 _ _ joint_diagonal (x,y)
  rw [project_diagonal,project_diagonal,component_fst h,component_snd h] at he
  exact (component_fst h _).symm.trans (congrArg Prod.fst he)

theorem component_zero (h : Observable F) : component F 0=0 := by
  have hn : PhaseUnit (-1) := by
    change star (-1)*(-1)=1
    rw [star_neg,star_one]; grind
  have he := component_phase h _ hn 0
  have ht := NativeCauchyScalars.half_doubles
  rw [show (0 : Scalar)*(-1)=0 by grind] at he
  grind only

theorem component_add (h : Observable F) (x y : Scalar) :
    component F (x+y)=component F x+component F y := by
  have h1 := component_midpoint h x y
  have h2 := component_midpoint h (x+y) 0
  rw [show (x+y)+0=x+y by grind,component_zero h] at h2
  have ht := NativeCauchyScalars.half_doubles
  grind only

/-- The commutation relation extends to every coordinate multiplier. Closure
under inverse is proved by substitution into the commutation equation. -/
theorem component_mul (h : Observable F) (a x : Scalar) :
    component F (x*a)=component F x*a := by
  apply unit_phase_generates_scalar (fun a => ∀ x, component F (x*a)=component F x*a)
    ?_ ?_ ?_ ?_ (component_phase h) a x
  · intro b hb z
    have he := component_add h (z*b) (z*(-b))
    rw [show z*b+z*(-b)=0 by grind,component_zero h,hb] at he
    grind only
  · intro b c hb hc z
    rw [show z*(b+c)=z*b+z*c by grind,component_add h,hb,hc]
    grind
  · intro b c hb hc z
    rw [show z*(b*c)=z*b*c by grind,hc,hb]
    grind
  · intro b hb hn z
    have he := hb (z*b⁻¹)
    have hi : b⁻¹*b=1 := NativeCauchyScalarInverse.inverse_mul_cancel _ hn
    rw [show z*b⁻¹*b=z by grind] at he
    exact (show component F (z*b⁻¹)=component F (z*b⁻¹)*b*b⁻¹ by grind).trans
      (congrArg (fun t => t*b⁻¹) he.symm)

theorem observable_eq (h : Observable F) : F=scalarAction (component F 1) := by
  have hg (t : Scalar) : component F t=component F 1*t := by
    have he := component_mul h t 1
    rw [show (1 : Scalar)*t=t by grind] at he
    exact he
  funext x
  exact Prod.ext ((component_fst h x).trans (hg _)) ((component_snd h x).trans (hg _))

theorem observable_iff (F : Point → Point) :
    Observable F ↔ ∃ a, F=scalarAction a ∧ ∀ b, F=scalarAction b → b=a := by
  constructor
  · intro h
    exact ⟨_,observable_eq h,fun b hb => scalarAction_faithful _ _
      (fun x => congrFun (hb.symm.trans (observable_eq h)) x)⟩
  · rintro ⟨a,rfl,_⟩
    exact scalar_observable a

theorem observable_additive (h : Observable F) (x y : Point) :
    F (pointAdd x y)=pointAdd (F x) (F y) := by
  rw [observable_eq h]
  apply Prod.ext <;> simp only [scalarAction,pointAdd] <;> grind

theorem observable_inverse (h : Observable F) (hn : F ≠ (fun _ => origin)) :
    ∃ G, Observable G ∧ (∀ x, G (F x)=x) ∧ (∀ x, F (G x)=x) ∧
      ∀ H, (∀ x, F (H x)=x) → H=G := by
  obtain ⟨a,rfl,_⟩ := (observable_iff _).mp h
  have ha : a ≠ 0 := fun he => hn (he ▸ funext NativeCompletedCompanionScalars.scalarAction_zero)
  exact ⟨_,scalar_observable a⁻¹,NativeCompletedCompanionScalars.inverse_left _ ha,
    NativeCompletedCompanionScalars.inverse_right _ ha,
    NativeCompletedCompanionScalars.inverse_unique _ ha⟩

end Concise.NativeSelection
