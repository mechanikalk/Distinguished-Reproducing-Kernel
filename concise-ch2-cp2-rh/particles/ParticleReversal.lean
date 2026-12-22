import ParticleSymbols
import RHCasimir
import RHGraphLine

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Reversing the four measured components preserves the readings
    exactly at critical spread, equivalently at unit squared radius.
    The endpoint comparison excludes the blank quadrance where
    the middle components both vanish. -/
theorem particle_reversal (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (hit : K x x z) :
    ∃ a b c d h q s m y B C D,
      ap_value Q e o x x a ∧ IntrinsicSum Q e a h ∧
      RayLaw Q e o (fun v u => K v x u) x e b c d ∧
      hs_read Q e o true e x e o q s ∧ IntrinsicSum Q q s e ∧
      am_mul Q e o h s e ∧ am_mul Q e o h q a ∧
      PlaneDet Q e o f (ChartMetric Q e o true x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o true x x) m ∧
      ro_positive Q e o m ∧ am_mul Q e o z m e ∧
      rball Q e o y ∧ ap_value Q e o y y q ∧ L y y z ∧
      am_mul Q e o m b B ∧ am_mul Q e o m c C ∧ am_mul Q e o m d D ∧
      hs_cube Q e o s m ∧ hs_cube Q e o q D ∧
      (∃ u v i j, am_mul Q e o s s u ∧ am_mul Q e o q q v ∧
        am_mul Q e o q u i ∧ am_mul Q e o s v j ∧
        am_mul Q e o t i B ∧ am_mul Q e o t j C) ∧
      RayValue Q e o e m B C D e ∧
      ((SameRow Q m D ∧ SameRow Q B C) ↔ Critical Q e o s) ∧
      (Critical Q e o s ↔ SameRow Q a e) ∧
      ∃ h', IntrinsicSum Q q h' s ∧
        (Critical Q e o s ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
          (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L h' I F R) := by
  obtain ⟨a,b,c,d,h,q,s,m,y,B,C,D,xx,ea,law,read,qs,hs,hq,metric,response,pm,zm,
    ball,yy,ly,mb,mc,md,sm,qD,⟨u,v,i,j,ss,qq,qu,sv,ti,tj⟩,total⟩ :=
    particle_symbols w kc lp two three hit
  have ph := ro_rise w (ro_diag w xx) (ro_unit w) (an_swap w ea)
  have ps := inverse_positive w ph hs
  have critical : Critical Q e o s ↔ SameRow Q q s := by
    refine (line_at w (ro_self w ps.1)).trans ?_
    exact ⟨fun pair => (an_group w).cancel (an_swap w qs) pair am_refl,
      fun same => (ag_rows w same am_refl am_refl).mp qs⟩
  obtain ⟨h',qh⟩ := (an_group w).reversible.onto q s
  have rs := am_star_axis w (ro_self w ps.1)
  have joined : Critical Q e o s ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
          (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L h' I F R := by
    constructor
    · intro line
      obtain ⟨I,F,_,idx,_,null⟩ :=
        graph_line_witness w kc lp rs (an_swap w qs) qh line
      exact ⟨X,I,F,_,idx,null⟩
    rintro ⟨_,_,_,_,idx,null⟩
    exact graph_null_line w kc lp rs (an_swap w qs) qh idx null
  refine ⟨a,b,c,d,h,q,s,m,y,B,C,D,xx,ea,law,read,qs,hs,hq,metric,response,pm,zm,
    ball,yy,ly,mb,mc,md,sm,qD,⟨u,v,i,j,ss,qq,qu,sv,ti,tj⟩,total,?_,
    critical.trans (am_cancel w ph.2 hq hs),h',qh,joined⟩
  refine Iff.trans ?_ critical.symm
  constructor
  · rintro ⟨ends,middle⟩
    have nq : ¬ SameRow Q q o := fun qo =>
      pm.2 (am_trans ends ((hs_cube_zero w qD).mpr qo))
    have nt := roc_live w (rc_succ (count_one w) two) three
    have ij := (am_cancel w nt ti tj).mpr middle
    obtain ⟨p,qp,_⟩ := am_total w (ad_axis w qq) s
    have sp := aq_comm w qp (ad_axis w ss)
    have si := raq_cross w qp ss qu
    have qj := raq_cross w sp qq sv
    have rp := am_closed w qp (ad_axis w ss)
    exact (am_cancel w (aq_live w qp nq ps.2) (aq_comm w qj rp) (aq_comm w si rp)).mpr
      (am_rev ij)
  intro same
  obtain ⟨_,uu,smul⟩ := sm
  obtain ⟨_,vv,qmul⟩ := qD
  have ends := am_congr w smul qmul (am_rev same) (am_congr w uu vv (am_rev same) (am_rev same))
  have ij := am_congr w qu sv same (am_congr w ss qq (am_rev same) (am_rev same))
  exact ⟨ends,am_congr w ti tj am_refl ij⟩

#print axioms particle_reversal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
