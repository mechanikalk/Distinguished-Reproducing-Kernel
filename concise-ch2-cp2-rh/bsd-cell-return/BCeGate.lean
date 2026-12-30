import BCeWide
import BCeSearch
import BCePole
import BCeDivision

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

/-- A fixed family, independent of A, B, the testing prime and the
    divisor depth. It contains all pairs in the box with a pole at n. -/
def BCeGate (Q : X → X → Prop) (e o n r x y : X) : Prop :=
  BCeIn Q e o r x y ∧ BPoAt Q e o n n x

theorem bce_code (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hp : CountPrime Q e o p) (pp : am_mul Q e o p p m)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (pd : ¬ CountDvd Q e o p d)
    (ha : Whole Q e o a) (hb : Whole Q e o b) (t : X) :
    (∃ x y, am_mul Q e o d x a ∧ am_mul Q e o d y b ∧ BPoAt Q e o n n x ∧
      BVCell Q e o p x y t) ∨
    ¬ (∃ x y, am_mul Q e o d x a ∧ am_mul Q e o d y b ∧ BPoAt Q e o n n x ∧
      BVCell Q e o p x y t) := by
  obtain ⟨x,dx⟩ := by_div w (cd_axis w hd) nd a
  obtain ⟨y,dy⟩ := by_div w (cd_axis w hd) nd b
  rcases bce_pole w prime (show ZRational Q e o x from ⟨d,a,hd,nd,ha,dx⟩) with pole|clear
  · rcases bce_cell_test w hp pp hd pd ha hb dx dy t with cell|no
    · exact .inl ⟨x,y,dx,dy,pole,cell⟩
    exact .inr (fun ⟨_,_,du,dv,_,hit⟩ => no (bv_cell_move w hit
      ((am_cancel w nd du dx).mpr am_refl) ((am_cancel w nd dv dy).mpr am_refl) am_refl))
  exact .inr (fun ⟨_,_,du,_,hit,_⟩ => clear (bpo_move w hit ((am_cancel w nd du dx).mpr am_refl)))

/-- Decide membership on the whole grid by three bounded scans. -/
theorem bce_gate (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hr : rc_count Q e o r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p) (pp : am_mul Q e o p p m) (t : X) :
    BVMarked Q e o p (BCeGate Q e o n r) t ∨ ¬ BVMarked Q e o p (BCeGate Q e o n r) t := by
  let code := fun d a b => ∃ x y, am_mul Q e o d x a ∧ am_mul Q e o d y b ∧
    BPoAt Q e o n n x ∧ BVCell Q e o p x y t
  let pos := fun d a => ∃ b, Box Q e o b r ∧ code d a b
  let good := fun d => ¬ SameRow Q d o ∧ ∃ a, Box Q e o a r ∧ pos d a
  have test : ∀ d, rc_count Q e o d → Within Q e o d r → good d ∨ ¬ good d := by
    intro d hd dr
    rcases hs_row_cases w d o with blank|nd
    · exact .inr (fun hit => hit.1 blank)
    have pd : ¬ CountDvd Q e o p d := fun hit =>
      read_no_back w wide.1 (within_trans w (divisor_within w hp.1 nd hit) dr)
    have first : ∀ a, Box Q e o a r → pos d a ∨ ¬ pos d a := by
      intro a ar
      refine bce_signed (C:=code d a) w hr
        (fun b br => bce_code w prime hp pp hd nd pd (be_integer w ar) (be_integer w br) t) ?_
      rintro b c bc ⟨x,y,dx,dy,rest⟩
      exact ⟨x,y,dx,am_move w dy am_refl am_refl bc,rest⟩
    have second : ∀ a c, SameRow Q a c → pos d a → pos d c := by
      rintro a c ac ⟨b,br,x,y,dx,dy,rest⟩
      exact ⟨b,br,x,y,am_move w dx am_refl am_refl ac,dy,rest⟩
    rcases bce_signed w hr first second with yes|no
    · exact .inl ⟨nd,yes⟩
    exact .inr (fun hit => no hit.2)
  have stable : ∀ d g, SameRow Q d g → good d → good g := by
    rintro d g dg ⟨nd,a,ar,b,br,x,y,dx,dy,rest⟩
    exact ⟨fun go => nd (am_trans dg go),a,ar,b,br,x,y,
      am_move w dx dg am_refl am_refl,am_move w dy dg am_refl am_refl,rest⟩
  rcases bce_search w hr test stable with ⟨d,hd,dr,nd,a,ar,b,br,x,y,dx,dy,pole,cell⟩|no
  · exact .inl ⟨x,y,⟨⟨d,a,b,hd,nd,dr,dx,dy,ar,br⟩,pole⟩,cell⟩
  refine .inr ?_
  rintro ⟨x,y,⟨⟨d,a,b,hd,nd,dr,dx,dy,ar,br⟩,pole⟩,cell⟩
  exact no ⟨d,hd,dr,nd,a,ar,b,br,x,y,dx,dy,pole,cell⟩

#print axioms BCeGate
#print axioms bce_code
#print axioms bce_gate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
