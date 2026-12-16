import SignedCoverage

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

def hs_preserves (Q : X → X → Prop) (e o : X) (sign : Bool)
    (R : (X × X) → (X × X) → Prop) :=
  ∀ {A B U V}, R A U → R B V → ∀ r, hs_form Q e o sign A B r ↔ hs_form Q e o sign U V r

/-- For a total action, row bijectivity, addition and scalar transport.
    J is the adjoint for reversal and row agreement for preservation. -/
def hs_rigid (Q : X → X → Prop) (e o : X) (R : (X × X) → (X × X) → Prop)
    (J : X → X → Prop) :=
  hs_onto Q e (hs_close Q R) ∧
  (∀ A B U V : X × X, Aligned Q e A.1 → Aligned Q e B.1 → R A U → R B V →
    (SameRow Q A.1 B.1 ∧ SameRow Q A.2 B.2 ↔ SameRow Q U.1 V.1 ∧ SameRow Q U.2 V.2)) ∧
  (∀ A B C U V W : X × X, Aligned Q e A.1 → Aligned Q e B.1 → R A U → R B V → R C W →
    IntrinsicSum Q A.1 B.1 C.1 → IntrinsicSum Q A.2 B.2 C.2 →
    IntrinsicSum Q U.1 V.1 W.1 ∧ IntrinsicSum Q U.2 V.2 W.2) ∧
  (∀ A B U V : X × X, ∀ l m, Aligned Q e A.1 → R A U → R B V →
    J l m → hs_smul Q e o l A B → hs_smul Q e o m U V)

theorem hs_reversing_rigid (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (all : hs_defined Q e R) : hs_rigid Q e o R (am_star Q e o) := by
  have cover := hs_cover w law all
  have closedLaw : hs_reversal Q e o sign (hs_close Q R) := hs_close_law w law
  refine ⟨cover,fun _ _ _ _ => hs_row_iff w law all,?_,?_⟩
  · intro A B C U V W ra rb au bv cw ab xy
    exact hs_force_sum w closedLaw cover ra rb (hs_include au) (hs_include bv) (hs_include cw) ab xy
  intro A B U V l m ra au bv lm la
  exact hs_force_scale w closedLaw cover ra (hs_include au) (hs_include bv) lm la

/-- Compose on the input side with the recovered mirror. Both factors
    reverse the pairing, so the two conjugations on a scalar cancel. -/
theorem hs_preserving_rigid (w : rw_marked Q e o f M D P) (law : hs_preserves Q e o sign R)
    (all : hs_defined Q e R) : hs_rigid Q e o R (SameRow Q) := by
  let S := fun A U : X × X => ∃ B, hs_mirror Q e o f A B ∧ R B U
  have mir : hs_reversal Q e o sign (hs_mirror Q e o f) := hs_mirror_law w sign
  have total : hs_defined Q e (hs_mirror Q e o f) := fun A => hs_mirror_total w (A := A)
  have rev : hs_reversal Q e o sign S := by
    rintro A B U V ⟨_,ac,cu⟩ ⟨_,bd,dv⟩ r
    exact (mir ac bd r).trans (law dv cu r)
  have full : hs_defined Q e S := by
    intro A ra
    obtain ⟨B,ab⟩ := total A ra
    obtain ⟨U,bu⟩ := all B (hs_image_axis w mir ab ra)
    exact ⟨U,B,ab,bu⟩
  obtain ⟨cover,rows,add,mul⟩ := hs_reversing_rigid w rev full
  have link {A B U : X × X} (ab : hs_mirror Q e o f A B) (au : R A U) : S B U :=
    ⟨A,hs_mirror_back w ab,au⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro U ru
    obtain ⟨A,ra,V,⟨B,ab,bv⟩,eq⟩ := cover U ru
    exact ⟨B,hs_image_axis w mir ab ra,V,bv,eq⟩
  · intro A B U V ra rb au bv
    obtain ⟨F,af⟩ := total A ra
    obtain ⟨G,bg⟩ := total B rb
    exact (hs_row_iff w mir total ra rb af bg).trans
      (rows F G U V (hs_image_axis w mir af ra) (hs_image_axis w mir bg rb) (link af au) (link bg bv))
  · intro A B C U V W ra rb au bv cw ab xy
    obtain ⟨F,af⟩ := total A ra
    obtain ⟨G,bg⟩ := total B rb
    obtain ⟨T,ct⟩ := total C (an_sum_axis w ra rb ab)
    obtain ⟨fg,pq⟩ := hs_force_sum w mir (hs_mirror_onto w) ra rb af bg ct ab xy
    exact add F G T U V W (hs_image_axis w mir af ra) (hs_image_axis w mir bg rb)
      (link af au) (link bg bv) (link ct cw) fg pq
  intro A B U V l m ra au bv lm la
  obtain ⟨F,af⟩ := total A ra
  obtain ⟨G,bg⟩ := total B (am_closed w la.1 ra)
  obtain ⟨k,_,lk,_⟩ := am_star_total w (ad_axis w la.1)
  have kf := hs_force_scale w mir (hs_mirror_onto w) ra af bg lk la
  exact mul F G U V k m (hs_image_axis w mir af ra) (link af au) (link bg bv)
    (am_star_move w (am_star_rev w lk) am_refl lm) kf

#print axioms hs_preserves
#print axioms hs_rigid
#print axioms hs_reversing_rigid
#print axioms hs_preserving_rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
