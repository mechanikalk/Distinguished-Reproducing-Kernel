import ParticleCompositionReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- At a nonzero section every gain is determined. The two nontrivial
    central gains recover the two fractional displacements. -/
theorem particle_center_character (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (td : am_mul Q e o t d e) (tp : am_mul Q e o t p r)
    (mm : am_mul Q e o m m n) (mn : am_mul Q e o m n e)
    (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n)
    (pos : Position Q e o K j i) (pf : PowerSpace Q e o K j F')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (off : ∀ u, IntrinsicSum Q z u i ↔ am_mul Q e o t u j) :
    (∀ h, MotionGain Q e o (am_mul Q e o m) F' h ↔ rpow_at Q e o m j h) ∧
      (MotionGain Q e o (am_mul Q e o m) F' m ↔ IntrinsicSum Q z d i) ∧
      (MotionGain Q e o (am_mul Q e o m) F' n ↔ IntrinsicSum Q z p i) ∧
      (SectionMove (am_mul Q e o m) F' F' ↔ SameRow Q z i ∨ IntrinsicSum Q z e i) := by
  have rm := ad_axis w mm
  have z0 := rpow_zero (o:=o) rm
  have z1 := rpow_one w rm
  have z2 := rpow_succ z1 two mm
  have z3 := rpow_succ z2 three mn
  have cases' := (particle_line_domain w kc two three four j i).mp pos
  have atJ : ∃ h, rpow_at Q e o m j h := by
    rcases cases' with ⟨jo,_⟩|⟨je,_⟩|⟨jr,_⟩|⟨jt,_⟩
    · exact ⟨e,rpow_move w z0 am_refl (am_rev jo) am_refl⟩
    · exact ⟨m,rpow_move w z1 am_refl (am_rev je) am_refl⟩
    · exact ⟨n,rpow_move w z2 am_refl (am_rev jr) am_refl⟩
    exact ⟨e,rpow_move w z3 am_refl (am_rev jt) am_refl⟩
  have read : ∀ h, MotionGain Q e o (am_mul Q e o m) F' h ↔ rpow_at Q e o m j h := by
    have gain : ∀ {q}, rpow_at Q e o m j q → MotionGain Q e o (am_mul Q e o m) F' q :=
      fun pow => particle_joint_scalar_gain w kc two three (R':=am_mul Q e o m) (a:=m)
        (fun _ _ => Iff.rfl) pf pow
    intro h
    refine ⟨?_,fun pow => gain pow⟩
    intro test
    obtain ⟨x,a,fx,na⟩ := live
    obtain ⟨y,xy,_⟩ := am_total w rm x
    obtain ⟨b,fy⟩ := (particle_span w kc two three pf.1 y).1
    obtain ⟨c,pow⟩ := atJ
    exact rpow_move w pow am_refl am_refl
      (particle_action_cancel w na (gain pow x y a b xy fx fy) (test x y a b xy fx fy))
  have grade : ∀ u s, am_mul Q e o t u s → (IntrinsicSum Q z u i ↔ SameRow Q j s) := by
    intro u s ts
    exact (off u).trans ⟨fun tj => am_congr w tj ts am_refl am_refl,
      fun js => am_move w ts am_refl am_refl (am_rev js)⟩
  have fixed : SectionMove (am_mul Q e o m) F' F' ↔ rpow_at Q e o m j e := by
    refine (particle_factor_read w kc two three pf.1).trans (Iff.trans ?_ (read e))
    exact ⟨fun same x y a b xy fx fy => am_move w am_one_left am_refl am_refl
      (same x y a b xy fx fy),fun h x y a b xy fx fy =>
        am_congr w am_one_left (h x y a b xy fx fy) am_refl am_refl⟩
  have rt := ad_axis w td
  have at0 := (rc_add_zero w (x:=z) (y:=i) (a:=o) am_refl).symm.trans
    (grade o o (am_zero_right w rt))
  have at3 := grade e t (am_one_right w rt)
  refine ⟨read,(read m).trans (Iff.trans ?_ (grade d e td).symm),
    (read n).trans (Iff.trans ?_ (grade p r tp).symm),fixed.trans ?_⟩
  · refine ⟨?_,fun je => rpow_move w z1 am_refl (am_rev je) am_refl⟩
    intro pow
    rcases cases' with ⟨jo,_⟩|⟨je,_⟩|⟨jr,_⟩|⟨jt,_⟩
    · exact False.elim (me (rpow_congr w pow z0 am_refl jo))
    · exact je
    · exact False.elim (diff (rpow_congr w pow z2 am_refl jr))
    exact False.elim (me (rpow_congr w pow z3 am_refl jt))
  · refine ⟨?_,fun jr => rpow_move w z2 am_refl (am_rev jr) am_refl⟩
    intro pow
    rcases cases' with ⟨jo,_⟩|⟨je,_⟩|⟨jr,_⟩|⟨jt,_⟩
    · exact False.elim (ne (rpow_congr w pow z0 am_refl jo))
    · exact False.elim (diff (am_rev (rpow_congr w pow z1 am_refl je)))
    · exact jr
    exact False.elim (ne (rpow_congr w pow z3 am_refl jt))
  constructor
  · intro pow
    rcases cases' with ⟨jo,_⟩|⟨je,_⟩|⟨jr,_⟩|⟨jt,_⟩
    · exact .inl (at0.mpr jo)
    · exact False.elim (me (am_rev (rpow_congr w pow z1 am_refl je)))
    · exact False.elim (ne (am_rev (rpow_congr w pow z2 am_refl jr)))
    exact .inr (at3.mpr jt)
  rintro (zi|zi)
  · exact rpow_move w z0 am_refl (am_rev (at0.mp zi)) am_refl
  exact rpow_move w z3 am_refl (am_rev (at3.mp zi)) am_refl

#print axioms particle_center_character
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
