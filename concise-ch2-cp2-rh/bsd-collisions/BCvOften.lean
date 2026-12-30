import BCvIterate
import BCvSmall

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

/-- A fixed saving on multiples of every prime off a finite support
    forces the first scan to satisfy every square comparison. -/
theorem bcv_often (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (fac : BBFactors Q e o G)
    (linear : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → G n x → Box Q e o x n)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (saving : BVOutside Q e o (fun p =>
      ∀ n x z l, rc_count Q e o n → ¬ SameRow Q n o → CountDvd Q e o p n → G n x →
        am_mul Q e o s x z → am_mul Q e o d n l → Box Q e o z l)) :
    BCrSmall Q e o G := by
  obtain ⟨h,hh,nh,save⟩ := saving
  refine bcv_small w data linear ?_
  intro m hm nm
  obtain ⟨j,_,dm⟩ := cd_mul w hd hm
  obtain ⟨i,hi,di⟩ := be_mono w hd (be_pos w hm nm) (am_one_right w (cd_axis w hd)) dm
  obtain ⟨_,R,_,_,_,⟨src,pos,b,hb,bound⟩,reduce⟩ :=
    bcv_iterate w data fac linear hd nd ds hh nh save hi j m di hm
  refine ⟨R,b,src,hb,pos,bound,?_⟩
  intro n x u z hn nn nx nu uo mx
  obtain ⟨r,_,dn⟩ := cd_mul w hd hn
  obtain ⟨y,dz,_⟩ := am_total w (cd_axis w hd) z
  exact be_drop w hd nd hn (whole_mul w (.inl hm) (data.2.1 n x hn nn nx) mx) dz dn
    (reduce n u n x y r hn nn nu uo hn nn (fun _ _ pn _ => pn)
      nx (am_compose w dm mx dz) dn)

#print axioms bcv_often
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
