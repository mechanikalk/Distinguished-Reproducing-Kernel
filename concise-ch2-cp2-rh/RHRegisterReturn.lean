import RHRegisterInverse
import RHRefold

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


/-- Reading a later record recovers the input and the application
    of all stored statements. This direction needs no starting proof
    of the conjunction, no frame theorem, and no original datum. -/
theorem register_recover {Z : Prop} {B : OnFrame}
    {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {j : Y}
    {U V A D C E : Y → Y → Y → Prop} {T : Prop}
    (d : Bridge Q R F) (ej : F e j) (sep : ∀ a b, SameRow R a b → a=b)
    (ax : ∀ x y a, Radial Q e x → F x a → F y a → y=x)
    (k : ir_carry F K U) (l : ir_carry F L V)
    (path : hs_course A D (hs_ongoing R j U V ∧ Z ∧ (Z → AtSolution B)) C E T)
    (record : hs_member C E T) :
    Concise.ContactInput.datum Q ∧ Z ∧ AtSolution B := by
  obtain ⟨cont,z,derive⟩ := hs_course_read path (hs_member_read record)
  have shared := (cont True U V True hs_course_start).2.2.1
  have sol := (hs_shared_recover shared).1
  refine ⟨hs_exact_criterion.mpr ⟨e,K,L,hs_row_pull d ej k l sol,?_⟩,z,derive z⟩
  intro x y rx row
  obtain ⟨a,xa⟩ := d.left x
  obtain ⟨b,yb⟩ := d.left y
  have eq := (hs_row_names d sep yb xa).mp row
  exact ax x y a rx xa (eq ▸ yb)

/-- Quantify over the original input after fixing the proof inventory.
    Its occupied rows carry the complete inventory, its translation
    rule and the applications at both ends of every finite history. -/
theorem register_everywhere (Z : Prop) (B : OnFrame) (p : Z) (derive : Z → AtSolution B) :
    ∀ (X : Type) (Q : X → X → Prop), Concise.ContactInput.datum Q ↔
      ∃ (e : X) (K L : X → X → X → Prop)
        (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop) (j : Y) (U V : Y → Y → Y → Prop),
      Bridge Q R F ∧ F e j ∧ (∀ a b, SameRow R a b → a=b) ∧
      (∀ x y a, Radial Q e x → F x a → F y a → y=x) ∧
      ir_carry F K U ∧ ir_carry F L V ∧
      ∃ (o f : Y) (M D P : Y → Y → Prop) (i : Y) (H : Y → Y → Prop)
        (W : Type) (S : W → W → Prop) (a b c : W) (G : W → Y)
        (sp : Spine S a b c) (A : Y → Y → Y → Prop),
      FullReply U A ∧ ∀ C E T,
      hs_course A (hs_dual A) (hs_ongoing R j U V ∧ Z ∧ (Z → AtSolution B)) C E T →
      hs_member C E T ∧
      hs_member C E (B Y R j o f M D P i H U V W S a b c G sp ∧
        B Y R j o f M D P i H C E W S a b c G sp ∧ (∀ J, J ↔ hs_member C E J)) := by
  intro X Q
  constructor
  · intro h
    obtain ⟨e,K,L,Y,R,F,j,U,V,d,ej,sep,ax,k,l,saved⟩ := registers_from_datum h
    have reg := hs_member_read saved
    have cont := registers_read reg
    obtain ⟨o,f,M,D,P,i,H,W,S,a,b,c,G,sp,_,_,_,_,_,_,⟨A,reply⟩,all⟩ := reg
    refine ⟨e,K,L,Y,R,F,j,U,V,d,ej,sep,ax,k,l,o,f,M,D,P,i,H,W,S,a,b,c,G,sp,A,reply,?_⟩
    intro C E T path
    obtain ⟨_,read,both⟩ := all Z B p (derive p) _ _ _ _ (hs_after_reply reply path)
    obtain ⟨_,start,finish,_,shared,_,_,_,_,_,_,_,_,rule⟩ := hs_member_read both
    exact ⟨read.mpr ⟨cont,p,derive⟩,(rule _).mp ⟨start,finish,rule⟩⟩
  rintro ⟨e,K,L,Y,R,F,j,U,V,d,ej,sep,ax,k,l,_,_,_,_,_,_,_,_,_,_,_,_,_,_,A,_,all⟩
  have first := (all A (hs_dual A) _ hs_course_start).1
  exact (register_recover d ej sep ax k l hs_course_start first).1

#print axioms register_recover
#print axioms register_everywhere
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
