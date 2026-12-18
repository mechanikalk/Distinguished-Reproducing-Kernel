import RHSignedTen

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
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

/-- These two product pairs use opposite and equal orders of the
    local roots, respectively. Both products are the same scalar k. -/
def TwoPencils (Q : X → X → Prop) (e o f h k u v x y p l s t : X) : Prop :=
  ∃ a b c d, am_mul Q e o x v a ∧ am_mul Q e o y u b ∧
    am_mul Q e o x u c ∧ am_mul Q e o y v d ∧ am_mul Q e o a b k ∧ am_mul Q e o c d k ∧
    SignedTen Q e o f h k v p y l x a b c d ∧
    ∀ sign,
      (s = t ↔ PencilHit Q e o f sign a b ∨ PencilHit Q e o f sign c d) ∧
      ((s = o ∧ t = o) ↔ PencilHit Q e o f sign a b ∧ PencilHit Q e o f sign c d)

theorem two_pencils (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (two : IntrinsicSum Q e e n) (energy : EnergyBisector Q e o h n m v p y l)
    (pn : ro_positive Q e o n) (pm : ro_positive Q e o m) (nm : am_mul Q e o n m k)
    (rv : Aligned Q e v) (ry : Aligned Q e y) (uv : am_mul Q e o u v n) (xy : am_mul Q e o x y m)
    (up : am_star Q e o u p) (xl : am_star Q e o x l)
    (prod : IncidenceProduct Q e o y l v p s t) : TwoPencils Q e o f h k u v x y p l s t := by
  obtain ⟨a,b,c,d,xv,yu,xu,yv,ab,cd,test⟩ := composite_matches w pin pn pm nm rv ry uv xy up xl
  refine ⟨a,b,c,d,xv,yu,xu,yv,ab,cd,signed_ten w pin two pn pm nm uv xy up xl xv xu ab cd energy,?_⟩
  intro sign
  obtain ⟨direct,swapped⟩ := test sign
  exact ⟨prod.2.1.trans
    ⟨fun h => h.elim (fun r => .inl (direct.mp r)) (fun r => .inr (swapped.mp r)),
     fun h => h.elim (fun r => .inl (direct.mpr r)) (fun r => .inr (swapped.mpr r))⟩,
    prod.2.2.trans ⟨fun h => ⟨direct.mp h.1,swapped.mp h.2⟩,
      fun h => ⟨direct.mpr h.1,swapped.mpr h.2⟩⟩⟩

/-- The same prime construction supplies both product pairs, the
    attained minima and the actions on the original two tables. -/
def TenPencils (Q : X → X → Prop) (e o f i : X) (K L : X → X → X → Prop) : Prop :=
  ∃ p q n m d b k h, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ IntrinsicSum Q n i q ∧
    IntrinsicSum Q n n d ∧ IntrinsicSum Q d e m ∧ PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧
    NormAt Q e o p n ∧ NormAt Q e o q m ∧ am_mul Q e o p q b ∧
    am_mul Q e o n m k ∧ NormAt Q e o b k ∧ IntrinsicSum Q e h o ∧
    (∀ u v x y, Aligned Q e v → Aligned Q e y → am_mul Q e o u v n → am_mul Q e o x y m →
      ∃ w l z t r s, am_star Q e o u w ∧ am_star Q e o x l ∧
        PolarMinimum Q e o v w e h z t ∧ PolarMinimum Q e o y l e h r s ∧
        (BisectorValue Q e o true e h y l v w o ↔ s = t) ∧
        TwoPencils Q e o f h k u v x y w l s t) ∧
    ∀ A B C, Aligned Q e A → ¬ SameRow Q A o → Aligned Q e B → ¬ SameRow Q B A →
      Aligned Q e C → ¬ SameRow Q C A →
      ∃ u v x y E j F w l r s z t,
        DeletionSquare Q e o A u x B C E j ∧ IntrinsicSum Q F j A ∧
        am_mul Q e o u v n ∧ am_mul Q e o x y m ∧ am_star Q e o u w ∧ am_star Q e o x l ∧
        PolarMinimum Q e o y l e h r s ∧ PolarMinimum Q e o v w e h z t ∧
        (BisectorValue Q e o true e h y l v w o ↔ s = t) ∧ TwoPencils Q e o f h k u v x y w l s t ∧
        ((s = o ∧ t = o) ↔
          (hs_central K (DeletionAction Q e o p A B) ∧ hs_central L (DeletionAction Q e o p A B)) ∧
          (hs_central K (DeletionAction Q e o q A C) ∧ hs_central L (DeletionAction Q e o q A C))) ∧
        (CommonContact Q (DeletionAction Q e o p A B) (DeletionAction Q e o q A C)
          (DeletionAction Q e o b A F) ↔ s = o ∧ t = o)

theorem ten_pencils (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : TenPencils Q e o f i K L := by
  obtain ⟨p,q,n,m,d,b,k,h,ei,two,ni,four,five,hp,hq,pn,qm,pq,nm,bk,em,cmp,all⟩ :=
    prime_bisector w pin k' l' hi
  have nn : ro_positive Q e o n :=
    ⟨ro_diag w (norm_pair_axis w pn),fun z => hp.2.1 ((norm_zero w pn).mp z)⟩
  have mm : ro_positive Q e o m :=
    ⟨ro_diag w (norm_pair_axis w qm),fun z => hq.2.1 ((norm_zero w qm).mp z)⟩
  refine ⟨p,q,n,m,d,b,k,h,ei,two,ni,four,five,hp,hq,pn,qm,pq,nm,bk,em,?_,?_⟩
  · intro u v x y rv ry uv xy
    obtain ⟨p',l,z,t,r,s,up,xl,_,_,mt,ms,_,_,bis,energy,prod⟩ := cmp u v x y rv ry uv xy
    exact ⟨p',l,z,t,r,s,up,xl,mt,ms,bis,two_pencils w pin two energy nn mm nm rv ry uv xy up xl prod⟩
  intro A B C ra na rb db rc dc
  obtain ⟨u,v,x,y,p',l,E,j,F,_,_,_,_,_,_,r,s,z,t,sq,fj,uv,xy,up,xl,
    ⟨_,_,_,_,_,_,yy,_⟩,⟨_,_,_,_,_,_,vv,_⟩,ms,mt,bis,energy,prod,_,_,_,_,_,_,_,ret,_,contact⟩ :=
    all A B C ra na rb db rc dc
  exact ⟨u,v,x,y,E,j,F,p',l,r,s,z,t,sq,fj,uv,xy,up,xl,ms,mt,bis,
    two_pencils w pin two energy nn mm nm (hs_args w vv).1 (hs_args w yy).1 uv xy up xl prod,
    prod.2.2.trans ret,contact⟩

theorem ten_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧
      PencilLaws Q e o f ∧ TenPencils Q e o f i K L ∧
      hs_member K L (PencilLaws Q e o f ∧ TenPencils Q e o f i K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have law := pencil_laws w pin
  have both := ten_pencils w pin k' l' hi
  exact ⟨e,o,f,i,K,L,ra_origin w,hi,hs_at_pair sol pin,law,both,(hs_member_rule sol _).mp ⟨law,both⟩⟩

theorem ten_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧
      PencilLaws Q e o f ∧ TenPencils Q e o f i K L ∧
      hs_member K L (PencilLaws Q e o f ∧ TenPencils Q e o f i K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,ten_from_datum h⟩

#print axioms TwoPencils
#print axioms two_pencils
#print axioms TenPencils
#print axioms ten_pencils
#print axioms ten_from_datum
#print axioms ten_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
