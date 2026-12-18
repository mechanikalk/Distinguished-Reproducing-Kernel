import RHShearDiagonal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- Entrywise return supplies symmetry and the unit. The shear
    comparison supplies the motion and the two readings together. -/
theorem shear_common (joint : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e := by
  obtain ⟨equal,R,f,rot,fe,law⟩ := joint
  obtain ⟨sym,loop,whole⟩ := self_return_iff.mp equal
  obtain ⟨both,move⟩ := shear_rank sym loop whole rot fe law
  obtain ⟨j,ej⟩ := rot.1.left e
  exact ⟨sym,loop,whole,R,R,f,j,contact_transport rot.1,fe,ej,(rot.1.edge ej ej).mp loop,
    fun x u xu y yx => rot.2 x u xu y (frame_direction.mp yx),both,move⟩

theorem shear_point_cycle (common : (∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :
    ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n := by
  apply (early_alternatives common).2.2.mp
  obtain ⟨sym,loop,whole,_,_,_,_,tr,fe,ej,jj,quiet,both,_,_,m,fy,ye⟩ := common
  obtain ⟨rot,_,_,_,_,_,cover⟩ := early_prepare sym loop whole tr fe ej jj quiet both m fy ye
  have run := ((raw_whole sym loop).mp whole).1
  intro x a xe read blank
  have same := (frame_directional sym).mpr (early_diag_silent sym loop blank rot fe run cover xe read)
  have row := (point x a).mpr ⟨.inr (fun ⟨t,_,at'⟩ => blank t at'),fun t xt => (same t xt).symm⟩
  exact blank e ((row e).mpr xe)

/-- The same pair of operators follows either from recognition of
    rows or from the absence of a diagonal in the opposite table. -/
theorem shear_adjoints (joint : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t)
    (side : (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∨
      (∀ b n u, Origin Q b → IntrinsicSum Q n u b → ¬ Q n u)) :
    ∃ o H i n b, Origin Q o ∧ Contact.Paired Q H H ∧
      H e i ∧ H i n ∧ H n b ∧ H b e ∧ ¬ Contact.Row Q e n ∧
      (∀ x y z, H x y → H y z → IntrinsicSum Q x z o) ∧
      (∀ x y u v a c, H x u → H y v → RawRead Q e u y a → RawRead Q e x v c →
        IntrinsicSum Q a c o) ∧
      (∀ x y u v r s, H x u → H u r → H y v → H v s → ∀ a,
        RawRead Q e r y a ↔ RawRead Q e x s a) := by
  have common := shear_common joint
  have turn := side.elim (shear_point_cycle common) (shear_cycle common)
  obtain ⟨o,H,_,i,n,b,z,p,_,ei,hn,nb,be,ne,_,_,half,skew,self,_⟩ := early_joint common turn
  exact ⟨o,H,i,n,b,z,p,ei,hn,nb,be,ne,half,skew,self⟩

#print axioms shear_common
#print axioms shear_point_cycle
#print axioms shear_adjoints
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
