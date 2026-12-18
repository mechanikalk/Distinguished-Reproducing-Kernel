import RHIndexExchange
import RHIndexPair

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {u' v' : ι → X → Prop} {u₁ v₁ u₂ v₂ : ι → X} {N : ι → ι → X}

/-- The Hermitian condition concerns entries, before any action on vectors. -/
def HermitianEntries (Q : X → X → Prop) (e o : X) {ι : Type} (I : ι → Prop) (N : ι → ι → X) :=
  ∀ i j, I i → I j → am_star Q e o (N i j) (N j i)

/-- Row sums of the matrix-vector product over the enumerated indices. -/
def IndexAction (Q : X → X → Prop) (e o : X) {ι : Type} (I : ι → Prop)
    (H : (ι → X → Prop) → X → Prop) (N : ι → ι → X) (u v : ι → X) :=
  ∀ i, I i → H (fun j => am_mul Q e o (u j) (N i j)) (v i)

theorem index_star (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (h : H u' x) (xy : am_star Q e o x y)
    (axis : ∀ i b, I i → u' i b → Aligned Q e b)
    (step : ∀ i b c, I i → u' i b → am_star Q e o b c → v' i c) : H v' y := by
  refine sum (fun S F => IndexSum Q o S F ∧ ((∀ i b, S i → u' i b → Aligned Q e b) →
    (∀ i b c, S i → u' i b → am_star Q e o b c → v' i c) →
    ∀ r t, F u' r → am_star Q e o r t → F v' t)) ?_ ?_ |>.2 axis step x y h xy
  · refine ⟨index_empty,?_⟩
    intro _ _ r t hr rt
    cases hr
    exact pin (rw_exact pin (am_null w)) ((aq_star_zero w rt).mpr am_refl)
  intro S F i prev fresh
  refine ⟨index_next prev.1 fresh,?_⟩
  rintro ax all r t ⟨b,c,hb,hc,bc⟩ rt
  have sub := fun l z hl => ax l z (Or.inl hl)
  obtain ⟨j,_,bj,_⟩ := am_star_total w (index_axis w prev.1 sub hb)
  obtain ⟨k,_,ck,_⟩ := am_star_total w (ax i c (.inr rfl) hc)
  obtain ⟨l,jk⟩ := (an_group w).reversible.toProbeSum.total j k
  exact ⟨j,k,prev.2 sub (fun l p q hl => all l p q (.inl hl)) b j hb bj,all i c k (.inr rfl) hc ck,
    (ag_rows w am_refl am_refl (am_star_congr w (ap_star_add w bj ck bc jk) rt am_refl)).mp jk⟩

/-- Each output coordinate exists and is unique on the separated axis. -/
theorem index_row (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (entry : HermitianEntries Q e o I N)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) (i : ι) (hi : I i) :
    ∃ x, H (fun j => am_mul Q e o (u₁ j) (N i j)) x ∧ Aligned Q e x ∧
      ∀ y, H (fun j => am_mul Q e o (u₁ j) (N i j)) y → y = x := by
  obtain ⟨x,h⟩ := index_total (u':=fun j => am_mul Q e o (u₁ j) (N i j)) w sum (by
    intro j hj
    obtain ⟨z,prod,_⟩ := am_total w (ru j hj) (N i j)
    exact ⟨z,prod⟩)
  have rx := index_axis w sum (fun j _ hj p => am_closed w p (am_star_axis w (entry i j hi hj))) h
  exact ⟨x,h,rx,fun _ g => pin (rw_exact pin rx) (index_single (u':=fun j => am_mul Q e o (u₁ j) (N i j)) w sum
    (fun _ _ _ _ p q => am_congr w p q am_refl am_refl) g h)⟩

theorem index_action_axis (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (entry : HermitianEntries Q e o I N) (act : IndexAction Q e o I H N u₁ u₂)
    (i : ι) (hi : I i) : Aligned Q e (u₂ i) :=
  index_axis w sum (fun j _ hj p => am_closed w p (am_star_axis w (entry i j hi hj))) (act i hi)

/-- The two evaluations of the matrix pairing will use this very same
    table of scalar summands (u_j N_ij) times the conjugate of v_i. -/
def MatrixTerm (Q : X → X → Prop) (e o : X) {ι : Type} (N : ι → ι → X)
    (u v : ι → X) (i j : ι) (t : X) :=
  ∃ p b, am_mul Q e o (u j) (N i j) p ∧ am_star Q e o (v i) b ∧ am_mul Q e o p b t

theorem matrix_term_single (w : rw_marked Q e o f M D P) {i j : ι}
    (one : MatrixTerm Q e o N u₁ v₁ i j x)
    (two : MatrixTerm Q e o N u₁ v₁ i j y) : SameRow Q x y := by
  obtain ⟨_,_,p,b,pb⟩ := one
  obtain ⟨_,_,r,d,rd⟩ := two
  exact am_congr w pb rd (am_congr w p r am_refl am_refl) (am_star_congr w b d am_refl)

#print axioms HermitianEntries
#print axioms IndexAction
#print axioms index_star
#print axioms index_row
#print axioms index_action_axis
#print axioms MatrixTerm
#print axioms matrix_term_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
