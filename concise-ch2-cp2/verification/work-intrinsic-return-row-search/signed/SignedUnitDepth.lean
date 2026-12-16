import SignedUnitTrial
import RowDepth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

variable {I₀ I₁ I₂ I₃ I₄ : X → Prop}

/-- A change of center and the contact placements bound the
    number of successive strict refinements before any chart is built. -/
theorem hs_focus_cuts (s : hs_focus Q e o)
    (p : rd_cut Q I₀ I₁) (q : rd_cut Q I₁ I₂)
    (r : rd_cut Q I₂ I₃) (t : rd_cut Q I₃ I₄) : False := by
  obtain ⟨a,_,_,_,i⟩ := p
  obtain ⟨b,u,iu,bu,j⟩ := q
  obtain ⟨c,v,jv,cv,k⟩ := r
  obtain ⟨_,d,kd,_⟩ := t
  obtain ⟨iv,bv⟩ := (j v).mp jv
  obtain ⟨jd,cd⟩ := (k d).mp kd
  obtain ⟨id',bd⟩ := (j d).mp jd
  have diff : ¬ SameRow Q a b := fun ab => bu ((ab u).mp ((i u).mp iu).2)
  have vd := hs_focus_unique s diff ((i v).mp iv).2 bv ((i d).mp id').2 bd
  exact cv ((rw_column s.1 vd).mpr cd)

/-- Cut first with the unit, then with the failed directional
    probe, then with the blank. The middle cut uses a common
    contact. If the unit itself survives, use another row on the
    unit column. -/
theorem hs_unit_cuts (s : hs_focus Q e o) (one : Q e e) (off : ¬ Aligned Q e z) :
    rd_cut Q (fun _ => True) (Q e) ∧
    rd_cut Q (Q e) (fun x => Q e x ∧ Q z x) ∧
    rd_cut Q (fun x => Q e x ∧ Q z x) (fun _ => False) := by
  obtain ⟨t,et,zt⟩ := hs_focus_meet s off
  obtain ⟨a,b,ae,be,diff⟩ := hs_focus_wide s
    ⟨e,e,rw_line.mp (.inl (fun _ => Iff.rfl)),one⟩ (hs_focus_live s)
  have lose {x : X} (xe : Q x e) (apart : ¬ SameRow Q x t) : ¬ Q z x :=
    fun zx => apart (hs_focus_unique s (fun r => off (rw_line.mp (.inl r)))
      (s.1 _ _ xe) zx et zt)
  refine ⟨⟨e,o,True.intro,fun h => s.2.1 e (s.1 _ _ h),
    fun _ => ⟨fun h => ⟨True.intro,h⟩,fun h => h.2⟩⟩,?_,
    ⟨o,t,⟨et,zt⟩,s.2.1 t,fun x => ⟨False.elim,fun h => s.2.1 x h.2⟩⟩⟩
  rcases hs_focus_decide s a t with same|other
  · exact ⟨z,b,s.1 _ _ be,lose be (fun bt => diff (fun k =>
      (same k).trans (bt k).symm)),fun _ => Iff.rfl⟩
  exact ⟨z,a,s.1 _ _ ae,lose ae other,fun _ => Iff.rfl⟩

/-- No numerical dimension, exponent, ordered field or second
    direction is supplied. The last cut empties the surviving row. -/
theorem hs_unit_depth (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (one : Q e e) (keep : hs_unit_trial Q e)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (joint : hs_rectangle Q e) (g : hs_col_action Q G) (oe : G o e) :
    (∃ z, rd_cut Q (fun _ => True) (Q e) ∧
      rd_cut Q (Q e) (fun x => Q e x ∧ Q z x) ∧
      rd_cut Q (fun x => Q e x ∧ Q z x) (fun _ => False)) ∧
    ∀ A B C D E, rd_cut Q A B → rd_cut Q B C → rd_cut Q C D → rd_cut Q D E → False := by
  have s := hs_unit_focus sym zero one keep turn joint g oe
  obtain ⟨z,off⟩ := hs_unit_outside zero one keep
  exact ⟨⟨z,hs_unit_cuts s one off⟩,fun _ _ _ _ _ => hs_focus_cuts s⟩

#print axioms hs_focus_cuts
#print axioms hs_unit_cuts
#print axioms hs_unit_depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
