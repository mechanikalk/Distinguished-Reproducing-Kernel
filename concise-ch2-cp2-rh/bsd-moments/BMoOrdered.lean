import BMoLoss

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

/-- An ordering on the coefficients themselves is rigid at any
    common positive successful depth. Only count inputs are compared. -/
theorem bmo_ordered (w : rw_marked Q e o f M D P)
    (lo : BOData Q e o F) (hi : BOData Q e o G) (nj : ¬ SameRow Q j o)
    (small : BOFades Q e o F j) (large : BOFades Q e o G j)
    (le : ∀ n a b, rc_count Q e o n → ¬ SameRow Q n o → F n a → G n b → Within Q e o a b) :
    BOAgree Q e o F G := by
  let R : X → X → Prop := fun n v => ∃ x y, F n x ∧ G n y ∧ IntrinsicSum Q x v y
  have grp := an_group w
  have pos : ∀ n v, rc_count Q e o n → ¬ SameRow Q n o → R n v → rc_count Q e o v := by
    rintro n v hn nn ⟨x,y,nx,ny,xv⟩
    obtain ⟨r,hr,xr⟩ := le n x y hn nn nx ny
    exact count_move w hr (grp.cancel xr xv am_refl)
  have keep : BOData Q e o R := by
    refine ⟨?_,fun n x hn nn nx => .inl (pos n x hn nn nx),?_⟩
    · intro n hn nn
      obtain ⟨x,nx⟩ := lo.1 n hn nn
      obtain ⟨y,ny⟩ := hi.1 n hn nn
      obtain ⟨v,_,xv⟩ := le n x y hn nn nx ny
      exact ⟨v,x,y,nx,ny,xv⟩
    rintro n m u v hn nn nm ⟨x,y,nx,ny,xu⟩ ⟨r,s,mr,ms,rv⟩
    exact grp.cancel ((ag_rows w (lo.2.2 n m x r hn nn nm nx mr) am_refl
      (hi.2.2 n m y s hn nn nm ny ms)).mp xu) rv am_refl
  have add : ∀ n v x y, rc_count Q e o n → ¬ SameRow Q n o →
      R n v → F n x → G n y → IntrinsicSum Q v x y := by
    rintro n v x y hn nn ⟨a,b,na,nb,av⟩ nx ny
    exact an_swap w ((ag_rows w (lo.2.2 n n a x hn nn am_refl na nx) am_refl
      (hi.2.2 n n b y hn nn am_refl nb ny)).mp av)
  intro d a b hd nd da db
  obtain ⟨i,_,ai⟩ := le d a b hd nd da db
  rcases hs_row_cases w i o with io|ni
  · exact (rc_add_zero w io).mp ai
  obtain ⟨k,hk,nk,loss⟩ := bmo_separate w keep lo hi add pos hd nd
    (show R d i from ⟨a,b,da,db,ai⟩) ni
  obtain ⟨H,path,thin⟩ := small
  exact (bmo_loss_not w (bo_layer w lo path).2 ⟨k,hk,nk,loss j nj large H path⟩ thin).elim

#print axioms bmo_ordered
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
