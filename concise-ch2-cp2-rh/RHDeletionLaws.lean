import RHDeletionChange
import RHDeletionExtension
import RHMirrorLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}

/-- The two observations concern the original output names. The
    coefficient inputs are variable scalars on the recovered axis.
    Neither centrality nor reality of the shift is an input. -/
def DeletionLaws (Q : X → X → Prop) (e o i : X) (K L : X → X → X → Prop) : Prop :=
  MirrorLaws Q e o K L ∧
  (∀ p a b, Aligned Q e p → Aligned Q e a → Aligned Q e b → ¬ SameRow Q a o →
    ∃ d t m, IntrinsicSum Q b d a ∧ am_mul Q e o p d t ∧ am_mul Q e o m a t ∧
      (∀ r, am_mul Q e o r a t → r=m) ∧
      (∀ x y, DeletionAction Q e o p a b x y ↔ am_mul Q e o m x y) ∧
      (∀ x, ∃ y, DeletionAction Q e o p a b x y) ∧
      ((∃ z, K a a z ∧ K t t z) ↔ NormAt Q e o m e) ∧
      ((∃ z, L a a z ∧ L t t z) ↔ NormAt Q e o m e) ∧
      (NormAt Q e o m e ↔ hs_central K (DeletionAction Q e o p a b)) ∧
      (NormAt Q e o m e ↔ hs_central L (DeletionAction Q e o p a b)) ∧
      (((∃ R, TableAction K R ∧ R a t) ∨ (∃ R, TableAction L R ∧ R a t)) ↔
        hs_central K (DeletionAction Q e o p a b) ∧ hs_central L (DeletionAction Q e o p a b) ∧
        ∀ R, (hs_central K R ∨ hs_central L R) → R a t →
          ∀ x y, R x y ↔ DeletionAction Q e o p a b x y)) ∧
  (∀ p a b c s t, Aligned Q e p → Aligned Q e a → Aligned Q e b →
    ¬ SameRow Q a o → ¬ SameRow Q c o → am_mul Q e o c a s → am_mul Q e o c b t →
    ∀ x y, DeletionAction Q e o p a b x y ↔ DeletionAction Q e o p s t x y) ∧
  ∀ p n a c u, ¬ SameRow Q p o → NormAt Q e o p n →
    Aligned Q e a → ¬ SameRow Q a o → Aligned Q e c → ¬ SameRow Q c o →
    Aligned Q e u → ¬ SameRow Q u o →
    ∃ v b d h g x y l z r t,
      am_mul Q e o u v n ∧ IntrinsicSum Q b d a ∧ IntrinsicSum Q h g c ∧
      am_mul Q e o u d a ∧ am_mul Q e o v g c ∧
      am_mul Q e o a c x ∧ am_mul Q e o b h y ∧ IntrinsicSum Q u l v ∧
      (∀ B D, IntrinsicSum Q B D a → am_mul Q e o u D a → B=b ∧ D=d) ∧
      (∀ H G, IntrinsicSum Q H G c → am_mul Q e o v G c → H=h ∧ G=g) ∧
      SplitEnergy Q e o n u v l ∧ SplitAt Q e o n z u v ∧ am_mul Q e o n y r ∧
      am_mul Q e o z x t ∧ IntrinsicSum Q r t o ∧
      (SymmetricRead Q K L y x ↔ am_star Q e o z z) ∧
      (SymmetricRead Q K L y x ↔ (am_star Q e o u u ∧ am_star Q e o v v) ∨
        hs_central K (DeletionAction Q e o p a b)) ∧
      (hs_central K (DeletionAction Q e o p a b) ↔ am_star Q e o u v) ∧
      (hs_central K (DeletionAction Q e o p a b) ↔ hs_central L (DeletionAction Q e o p c h)) ∧
      (hs_central K (DeletionAction Q e o p a b) ↔
        SymmetricRead Q K L y x ∧ SymmetricRead Q K L l i)

theorem deletion_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : DeletionLaws Q e o i K L := by
  refine ⟨mirror_laws w pin k' l',?_,fun _ _ _ _ _ _ => deletion_change w pin,?_⟩
  · intro p a b rp ra rb live
    obtain ⟨d,t,m,bd,pd,ma,one,graph,all⟩ := deletion_total w pin rp ra rb live
    obtain ⟨ke,le,ck,cl⟩ := deletion_return w k' l' ra live bd pd ma
    exact ⟨d,t,m,bd,pd,ma,one,graph,all,ke,le,ck,cl,deletion_extension w k' l' ra live bd pd ma⟩
  intro p n a c u np pn ra na rc nc ru nu
  have nn := fun h => np ((norm_zero w pn).mp h)
  obtain ⟨v,vu⟩ := ap_divide w ru (norm_pair_axis w pn).1 nu
  have rv := ad_axis w vu
  have uv := aq_comm w vu ru
  have nv := fun z => nn ((am_zero w vu).mpr (.inl z))
  obtain ⟨b,d,rb,bd,ud,ab⟩ := deletion_data w pin ra ru nu
  obtain ⟨h,g,rh,hg,vg,ch⟩ := deletion_data w pin rc rv nv
  obtain ⟨x,ac,_⟩ := am_total w ra c
  obtain ⟨y,bh,_⟩ := am_total w rb h
  obtain ⟨l,ul⟩ := (an_group w).reversible.onto u v
  obtain ⟨z,r,t,sp,ny,zx,rt,read,either,adj,both,jet⟩ :=
    deletion_joint w pin k' l' np pn na nc rc rh bd hg ud vg ac bh uv
  refine ⟨v,b,d,h,g,x,y,l,z,r,t,uv,bd,hg,ud,vg,ac,bh,ul,ab,ch,
    split_energy w (ro_self w (ro_diag w (norm_pair_axis w pn))) rv uv ul,
    sp,ny,zx,rt,read,either,adj,both,?_⟩
  have skew := transpose_skew w k' l' hi (az_diff_axis w ru rv ul)
  apply (jet l ul).trans
  exact ⟨fun h => ⟨h.1,skew.mpr h.2⟩,fun h => ⟨h.1,skew.mp h.2⟩⟩

#print axioms deletion_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
