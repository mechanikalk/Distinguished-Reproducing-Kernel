import RHBiSeparate
import RHIndexConjugate


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F U V W Z : X × X}
variable {ι : Type} {I J : ι → Prop} {α β : ι} {Y : ι → X × X}
variable {H G : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X → Prop}

/-- Equality is decidable as a proposition on the enumerated labels. -/
theorem bi_cases (sum : IndexSum Q o I H) (hi : I α) (hj : I β) : α = β ∨ α ≠ β := by
  refine sum (fun S _ => S α → S β → α = β ∨ α ≠ β) (fun h => h.elim) ?_ hi hj
  rintro S F i ih fresh (a|rfl) (b|rfl)
  · exact ih a b
  · exact .inr (fun eq => fresh (eq ▸ a))
  · exact .inr (fun eq => fresh (eq.symm ▸ b))
  exact .inl rfl

theorem bi_unique (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (nr : ∀ A, ¬ PacketRadical Q e o sign I Y A) (hi : I α)
    (da : BiDual Q e o sign I Y α A) (db : BiDual Q e o sign I Y α B) :
    SameRow Q A.1 B.1 ∧ SameRow Q A.2 B.2 := by
  have g := an_group w
  obtain ⟨x,bx⟩ := g.reversible.onto B.1 A.1
  obtain ⟨y,by'⟩ := g.reversible.onto B.2 A.2
  have sub : PacketSpan Q e o I Y (x,y) := bi_diff w db.1 bx by' da.1
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  have rad : ∀ j, I j → hs_form Q e o sign (x,y) (Y j) o := by
    intro j hj
    rcases bi_cases sum hj hi with rfl|ne
    · exact hs_minus_left w da.2.1 db.2.1 bx by' (zero e).2
    exact hs_minus_left w (da.2.2 j hj ne) (db.2.2 j hj ne) bx by' (zero o).2
  have kill := (packet_perp w (bi_axis w ry sub)).mp rad
  have van : SameRow Q x o ∧ SameRow Q y o := by
    rcases hs_row_cases w x o with z|nz
    · rcases hs_row_cases w y o with u|nu
      · exact ⟨z,u⟩
      exact (nr (x,y) ⟨fun h => nu h.2,sub,kill⟩).elim
    exact (nr (x,y) ⟨fun h => nz h.1,sub,kill⟩).elim
  exact ⟨g.single ((ag_rows w am_refl van.1 am_refl).mp bx) (zero B.1).2,
    g.single ((ag_rows w am_refl van.2 am_refl).mp by') (zero B.2).2⟩

/-- The entries of the candidate inverse are computed as Gram readings
    of the constructed duals. No array of chosen vectors is required. -/
def BiInverse (Q : X → X → Prop) (e o : X) (sign : Bool) (I : ι → Prop)
    (Y : ι → X × X) (i j : ι) (a : X) :=
  ∃ A B, BiDual Q e o sign I Y i A ∧ BiDual Q e o sign I Y j B ∧ hs_form Q e o sign A B a

theorem bi_single (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (nr : ∀ A, ¬ PacketRadical Q e o sign I Y A) (hi : I α) (hj : I β)
    (a : BiInverse Q e o sign I Y α β x) (b : BiInverse Q e o sign I Y α β y) :
    SameRow Q x y := by
  obtain ⟨_,_,u,v,h⟩ := a
  obtain ⟨_,_,r,s,g⟩ := b
  obtain ⟨p,q⟩ := bi_unique w sum ry nr hi u r
  obtain ⟨k,l⟩ := bi_unique w sum ry nr hj v s
  exact hs_unique w (hs_move w h p q k l) g

theorem bi_hermitian (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (nr : ∀ A, ¬ PacketRadical Q e o sign I Y A) (hi : I α) (hj : I β)
    (a : BiInverse Q e o sign I Y α β x) (b : BiInverse Q e o sign I Y β α y) :
    am_star Q e o x y := by
  obtain ⟨A,B,u,v,h⟩ := a
  obtain ⟨z,_,st,_⟩ := am_star_total w (hs_axis w h)
  exact am_star_move w st am_refl
    (bi_single w sum ry nr hj hi ⟨B,A,v,u,hs_swap w h st⟩ b)

#print axioms bi_cases
#print axioms bi_unique
#print axioms BiInverse
#print axioms bi_single
#print axioms bi_hermitian
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
