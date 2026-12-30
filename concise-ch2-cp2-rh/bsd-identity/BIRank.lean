import BIRead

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
variable {K L : X → X → X → Prop}


variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {N : (X × (α → X)) × (X × (α → X))} {h g : X}

/-- Keep the squared displacement fixed, allowing every signed
    reading that gives it. -/
def BISigned (Q : X → X → Prop) (e o i z : X) {α : Type}
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X)))
    (U V : (X × (α → X)) × (X × (α → X))) : Prop :=
  ∃ h d, Aligned Q e h ∧ am_mul Q e o i h d ∧ am_mul Q e o d d z ∧
    HMEigen Q e o F R (HMCore Q e o F R N) h U V

/-- Two orthogonal states give a live minor. Against *all* retained
    tests every state has the readings of one of them up to scale. -/
def BIRankTwo (Q : X → X → Prop) (e o i z : X) {α : Type}
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) : Prop :=
  let state := BISigned Q e o i z F R N
  let line := fun U Y => ∃ s, ¬ SameRow Q s o ∧
    ∀ B, HMCore Q e o F R N B → HMRead Q e o F s U Y B
  ∃ U V Y Z a b c d m, state U V ∧ state Y Z ∧
    HTPair Q e o F U U a ∧ HTPair Q e o F U Y b ∧
    HTPair Q e o F Y U c ∧ HTPair Q e o F Y Y d ∧
    SameRow Q b o ∧ SameRow Q c o ∧ Area Q e o a c b d m ∧ ¬ SameRow Q m o ∧
    ∀ S T, state S T → line U S ∨ line Y S

theorem bi_rank (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (idx : IndexSum Q o I F) (seed : HOSpace Q e o F R N)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h a) (aa : am_mul Q e o a a z)
    (nz : ¬ SameRow Q z o)
    (full : ∀ k d, Aligned Q e k → am_mul Q e o i k d → am_mul Q e o d d z →
      ∃ U V, HMEigen Q e o F R (HMCore Q e o F R N) k U V) :
    BIRankTwo Q e o i z F R N := by
  obtain ⟨g,b,rg,ig,bb,_,ne,all⟩ := bi_signs w hi rh ih aa nz
  obtain ⟨U,V,one⟩ := full h a rh ih aa
  obtain ⟨Y,Z,two⟩ := full g b rg ig bb
  obtain ⟨u,uu,nu⟩ := one.2.1
  obtain ⟨y,yy,ny⟩ := two.2.1
  obtain ⟨v,uy,vo⟩ := bi_orthogonal w idx seed one two ne
  obtain ⟨r,yu,ro⟩ := bi_orthogonal w idx seed two one (fun same => ne (am_rev same))
  obtain ⟨m,prod,_⟩ := am_total w (ht_pair_axis w idx uu) y
  obtain ⟨p,vr,_⟩ := am_total w (ht_pair_axis w idx uy) r
  have po := (am_zero w vr).mpr (.inl vo)
  have add : IntrinsicSum Q p m m := an_swap w ((rc_add_zero w po).mpr am_refl)
  refine ⟨U,V,Y,Z,u,v,r,y,m,⟨h,a,rh,ih,aa,one⟩,⟨g,b,rg,ig,bb,two⟩,uu,uy,yu,yy,vo,ro,
    ⟨m,p,prod,vr,add⟩,aq_live w prod nu ny,?_⟩
  rintro S T ⟨k,d,rk,ik,dd,ev⟩
  rcases all k d rk ik dd with first|second
  · exact .inl (bi_line w idx seed one ev first)
  exact .inr (bi_line w idx seed two ev second)

#print axioms BISigned
#print axioms BIRankTwo
#print axioms bi_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
