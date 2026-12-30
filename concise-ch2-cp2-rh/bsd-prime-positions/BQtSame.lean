import BQtMix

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The multipliers and the combined reading are single-valued on rows. -/
theorem bqt_same (w : rw_marked Q e o f M D P) (data : BOData Q e o H)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (hn : rc_count Q e o n) (hm : rc_count Q e o m)
    (one : BQtMix Q e o H p q a b n m k d z)
    (two : BQtMix Q e o H p q a b n m k₁ d₁ z₁) :
    SameRow Q k k₁ ∧ SameRow Q d d₁ ∧ SameRow Q z z₁ := by
  obtain ⟨s,t,i,u,v,g,h',l,r,_,ai,si,bt,obs,alt,tp,sq,gh,st,tu,sv,lr⟩ := one
  obtain ⟨S',T',I',U',V',G',H',L',R',_,aI,SI,bT,ob,al,Tp,Sq,GH,ST,TU,SV,LR⟩ := two
  have grp := an_group w
  have tt := grp.single bt bT
  have ss := grp.cancel (an_swap w ((ag_rows w am_refl (grp.single ai aI) am_refl).mp si))
    (an_swap w SI) am_refl
  have gg := am_congr w tp Tp tt am_refl
  have hh := am_congr w sq Sq ss am_refl
  have uu := (bk_at_data w data hn).2.2 p p u U' hp np am_refl obs ob
  have vv := (bk_at_data w data hm).2.2 q q v V' hq nq am_refl alt al
  have ll := am_congr w tu TU tt uu
  have rr := am_congr w sv SV ss vv
  exact ⟨grp.single ((ag_rows w gg hh am_refl).mp gh) GH,am_congr w st ST ss tt,
    grp.single ((ag_rows w ll rr am_refl).mp lr) LR⟩

#print axioms bqt_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
