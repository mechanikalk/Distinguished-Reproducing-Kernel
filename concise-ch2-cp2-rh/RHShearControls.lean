import RHShearCriterion
import RHRivalSplit
import RHReadingFailure
import RHSelfFour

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


open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Concise.FieldModel.Euclid (Complex)

open Double

/-- The four-coordinate Hermitian example passes point recognition,
    exact reading return and the cycle. No incoming perpendicular
    mark can make even the single shear comparison pass. -/
theorem shear_four :
    let Q := Double.rel (F := Complex)
    let e := e4 (F := Complex)
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧
    (∃ R f, hs_perp_motion Q R ∧ R f e) ∧
    ∀ R f, hs_perp_motion Q R → R f e → ¬ (∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) := by
  intro Q e
  obtain ⟨ret,_,_,_,point,incoming,cycle,_⟩ := self_four_boundary
  refine ⟨ret,point,cycle,incoming,?_⟩
  intro R f rot fe law
  obtain ⟨sym,loop,whole⟩ := self_return_iff.mp ret
  have ne : ¬ Origin Q e := fun h => h e loop
  have nf : ¬ Origin Q f := fun h => ne ((rot.1.origin fe).mp h)
  exact no_pair_separates e f ne nf (shear_rank sym loop whole rot fe law).1

/-- Conjugating the test columns transports even the comparisons
    in which the old minor is zero. -/
theorem shear_split_all {F : Type} [Fld F] {f : Pt F} {M D P : Pt F → Pt F → Prop}
    (w : rw_marked ClaudeModel.Q pe po f M D P) :
    let Q := Split.bilinear (F := F)
    ∀ x y p z, ContactArea Q x y p z ↔ ∀ u v k l i j,
      ContactColumn Q x y u i → ContactColumn Q x y v j →
      ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l p t := by
  intro Q x y p z
  let J := fun y : Pt F => (y.1†,y.2†)
  have back : ∀ y, J (J y) = y := fun y => pair_eq (cjJ y.1) (cjJ y.2)
  obtain ⟨⟨_,v⟩,_⟩ := bare_transfer w (bare_level w).2
  have col (i j : Pt F) : Q i j ↔ ContactLevel ClaudeModel.Q i (J j) :=
    (rival_loop ⟨pe,Split.loop⟩ i j).symm.trans (rival_split_level w i j)
  have rev := rival_swap back col
  apply (rival_area_move Split.symmetric v.1 back col x y p z).trans
  apply ((bare_formula w).2.1 x (J y) p z).trans
  constructor
  · intro all u b k l i j ui bj
    obtain ⟨d,zd,pd⟩ := all u b (J k) (J l) i j
      (rival_column_move Split.symmetric v.1 back col ui)
      (rival_column_move Split.symmetric v.1 back col bj)
    have a := rival_minor_move v.1 Split.symmetric back rev zd
    have c := rival_minor_move v.1 Split.symmetric back rev pd
    rw [back,back] at a c
    exact ⟨d,a,c⟩
  intro all u b k l i j ui bj
  have a := rival_column_move v.1 Split.symmetric back rev ui
  have c := rival_column_move v.1 Split.symmetric back rev bj
  rw [back] at a c
  obtain ⟨d,zd,pd⟩ := all u b (J k) (J l) i j a c
  have h := rival_minor_move Split.symmetric v.1 back col zd
  have g := rival_minor_move Split.symmetric v.1 back col pd
  rw [back,back] at h g
  exact ⟨d,h,g⟩

/-- The split plane passes the universal area test and the return
    test. Its opposite has a witnessed diagonal contact. -/
theorem shear_split :
    let Q := Split.bilinear (F := Complex)
    let e := pe (F := Complex)
    ((∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t) ∧
    (∃ n u, IntrinsicSum Q n u po ∧ Q n u) ∧
    ¬ (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    ¬ (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) := by
  intro Q e
  obtain ⟨R,N,base⟩ := hs_model_base Complex
  obtain ⟨o,f,M,D,P,w⟩ := un_support.mpr (hs_frame_support.mp
    ⟨po,pf,R,N,base,hs_constructed_closure⟩)
  have zo := origin_iff'.mp (ra_origin w)
  subst o
  have all := shear_split_all w
  have ret := self_return_iff.mpr ⟨Split.symmetric,Split.loop,split_whole⟩
  have law := all pe pf pe
  have eq := shear_equivalences
    ⟨ret,_,_,Split.rotation,Split.across,law⟩
  have cover := contact_cover Split.symmetric Split.loop Split.blank Split.rotation
    Split.across Split.run Split.separate (fun x => (Split.read x).imp
      (fun _ r => ⟨frame_direction.mp r.1,(frame_directional Split.symmetric).mp r.2⟩))
  have rev := early_intrinsic_reversible Split.symmetric Split.loop Split.blank Split.rotation
    Split.across Split.run cover Split.separate Split.slide Split.shift_blank
  obtain ⟨x,a,r,read,blank,_⟩ := split_diagonal
  have xe := (raw_contact Split.symmetric Split.loop split_whole x pe).mpr r
  rw [Split.origin.mp blank] at read
  obtain ⟨n,u,nu,hit⟩ := shear_isotropic Split.symmetric Split.loop Split.blank
    Split.rotation Split.across Split.run cover rev xe read
  exact ⟨⟨ret,_,_,Split.rotation,Split.across,law⟩,⟨n,u,nu,hit⟩,
    fun p => eq.1.mp p po n u Split.blank nu hit,
    fun t => eq.2.1.mpr t po n u Split.blank nu hit⟩

#print axioms shear_four
#print axioms shear_split_all
#print axioms shear_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
