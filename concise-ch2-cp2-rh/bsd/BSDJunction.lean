import BSDOrder
import BSDPrime
import BSDLeading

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


variable {g h : X}

/-- All readings refer to the same cell. Its pairing is the displacement
    of the original probe. The first coefficient uses the squared displacement. -/
def BSDJunction (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n q x y a z : X) : Prop :=
  (BSDHidden Q K L x y ↔ ProbeTrace Q e o K L i a p o) ∧
  (∀ c t, HVCoefficient Q e o i z p c t ↔
    ProbeTrace Q e o K L i a p c ∧ SameRow Q t e) ∧
  (∀ C, HVSequence Q e o i p C → (BSDHidden Q K L x y ↔ BSDOrderOne Q o C z)) ∧
  (∃ h, Aligned Q e h ∧ am_mul Q e o i h a) ∧
  (∀ h r, Aligned Q e h → am_mul Q e o i h a → am_star Q e o p r →
    (BSDHidden Q K L x y ↔ am_mul Q e o h h q) ∧
    (BSDHidden Q K L x y → BSDGram Q e o K L p r q h ∧ BSDLeading Q e o K L i p r h)) ∧
  (BSDHidden Q K L x y →
    (∀ u, PrimeEquation Q e o i u → (ProbeTrace Q e o K L i a u o ↔ Associate Q e o i p u)) ∧
    (∀ b v, rpow_at Q e o p b v → (ProbeTrace Q e o K L i a v o ↔
      ∃ k l, rc_count Q e o k ∧ IntrinsicSum Q k k l ∧ IntrinsicSum Q l e b))) ∧
  ∃ k l b g u v m t d, K x y k ∧ L x y l ∧ IntrinsicSum Q a b o ∧ ac_recip Q e o g l ∧
    FibreCoordinates Q e o a b k g u v m ∧ FibrePoint Q e o m u v ∧ ¬ FibreCritical Q e o u v ∧
    JointCoordinates Q e o a k g v z t d ∧ am_mul Q e o a t d ∧ am_mul Q e o d d m ∧
    ProbeTrace Q e o K L i a p t ∧
    (JointCritical Q e o z t d ↔ BSDHidden Q K L x y) ∧
    (FibreSingular Q e o m ↔ SameRow Q a o ∨ BSDHidden Q K L x y) ∧
    NormAt Q e o p n

theorem bsd_junction (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (two : IntrinsicSum Q e e n)
    (ei : IntrinsicSum Q e i p) (hp : PrimeEquation Q e o i p)
    (norm : NormAt Q e o p n) (en : IntrinsicSum Q e n q)
    (xy : ap_value Q e o x y a) (aa : am_mul Q e o a a z) :
    BSDJunction Q e o K L i p n q x y a z := by
  have rz := am_closed w aa xy.1
  have root := bsd_hidden w kc lc xy aa two (an_swap w en)
  have trace := fun c => hj_trace (t:=c) w kc lc hi hp norm aa en
  have hidden := root.trans (trace o).symm
  refine ⟨hidden,?_,?_,?_,?_,?_,?_⟩
  · intro c t
    exact (bsd_coefficient w hi hp norm en rz).trans
      ⟨fun v => ⟨(trace c).mpr v.1,v.2⟩,fun v => ⟨(trace c).mp v.1,v.2⟩⟩
  · intro C seq
    constructor
    · exact fun hit => ⟨e,bsd_prime_trial w hi hp norm en rz (root.mp hit) seq,am_one_live w⟩
    rintro ⟨t,val,_⟩
    exact root.mpr ((bsd_coefficient w hi hp norm en rz).mp (hv_at seq val)).1
  · obtain ⟨j,_,ij,_⟩ := am_star_total w (turn_axis w hi)
    have ni : ¬ SameRow Q i o := fun io =>
      am_one_live w ((norm_zero w ⟨j,ij,(turn_star w hi ij).2⟩).mpr io)
    obtain ⟨h,hi'⟩ := ap_divide w (turn_axis w hi) xy.1 ni
    exact ⟨h,ad_axis w hi',aq_comm w hi' (turn_axis w hi)⟩
  · intro h r rh ih pr
    obtain ⟨s,ps,ns⟩ := id norm
    have pn := am_move w ns am_refl (am_star_congr w ps pr am_refl) am_refl
    obtain ⟨v,hh,_⟩ := am_total w rh h
    have test := hidden.trans ((hj_compare w kc lc hi hp pr pn en ih hh).2.trans
      (ho_live w kc lc pr pn en))
    exact ⟨test,fun hit => ⟨bsd_gram w kc lc pr pn en (test.mp hit),
      bsd_leading w kc lc hi hp pr pn en (test.mp hit)⟩⟩
  · intro hit
    exact ⟨fun _ hq => bsd_select w kc lc hi two ei hp norm xy hit hq,
      fun _ _ => hj_odd w kc lc hi hp norm aa (hidden.mp hit)⟩
  obtain ⟨⟨k,sk,_⟩,l,sl,_⟩ := ac_total w x y
  have xk := (kc _ _ _).mpr sk
  have xl := (lc _ _ _).mpr sl
  obtain ⟨b,g,neg,inv,bal⟩ := sight_cubic w kc lc xy xk xl
  obtain ⟨u,v,m,coords⟩ := fibre_extract bal
  obtain ⟨point,reg,_⟩ := fibre_measured w neg coords
  obtain ⟨Z,t,d,joint,nn,ad,dd,_⟩ := fibre_joint w neg coords
  obtain ⟨i',j',p',two',three',aZ,jt,jz,ev,gd,vd⟩ := joint
  have zz := am_congr w aZ aa am_refl am_refl
  have alt : JointCoordinates Q e o a k g v z t d :=
    ⟨i',j',p',two',three',aa,(ag_rows w am_refl zz am_refl).mp jt,
      am_move w jz am_refl zz am_refl,ev,gd,vd⟩
  have test := fibre_joint_test w neg coords alt (am_move w nn am_refl am_refl zz) ad dd
  have jq := (an_group w).single ((ag_rows w ((an_group w).single two' two)
    am_refl am_refl).mp three') (an_swap w en)
  have qt := (ag_rows w jq zz am_refl).mp jt
  have th : SameRow Q t o ↔ BSDHidden Q K L x y :=
    ⟨fun to' => root.mpr ((ag_rows w am_refl am_refl to').mp qt),
      fun hit => (an_group w).single qt (root.mp hit)⟩
  refine ⟨k,l,b,g,u,v,m,t,d,xk,xl,neg,inv,coords,point,reg,alt,ad,dd,
    (trace t).mpr qt,test.1.trans th,(fibre_singular w).trans ?_,norm⟩
  constructor
  · intro mo
    have do' := ((am_zero w dd).mp mo).elim (fun u => u) (fun u => u)
    rcases (am_zero w ad).mp do' with ao|to'
    · exact .inl ao
    exact .inr (th.mp to')
  intro cases'
  have do' := (am_zero w ad).mpr (cases'.imp (fun u => u) th.mpr)
  exact (am_zero w dd).mpr (.inl do')

#print axioms BSDJunction
#print axioms bsd_junction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
