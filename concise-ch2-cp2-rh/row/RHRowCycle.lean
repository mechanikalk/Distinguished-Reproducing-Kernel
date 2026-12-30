import RHAnchorReturn
import RHCycleLaws
import RHGramScale
import RHNormalizedCross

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

variable {sign : Bool} {ι : Type} {α β γ δ : ι}
variable {E : ι → ι → X → Prop} {A₁ A₂ A₃ A₄ : X × X}

/-- The closed walk 1 → 3 → 1 → 2 → 4 → 1. Exchanging 3 and 4
    leaves the same three connecting edges 31, 12, 41. -/
def RowCycle (Q : X → X → Prop) (e o : X) {ι : Type} (α β γ δ : ι) :=
  SnocEdge Q e o (SnocEdge Q e o (SnocEdge Q e o
    (SnocEdge Q e o (fun U => U α γ) γ α) α β) β δ) δ α

theorem row_word : EdgeWord Q e o α α (RowCycle Q e o α β γ δ) :=
  word_snoc (word_snoc (word_snoc (word_snoc word_edge)))

theorem row_product (w : rw_marked Q e o f M D P)
    (ac : E α γ a) (ca : E γ α i) (ab : E α β k) (bd : E β δ b) (da : E δ α j)
    (ra : Aligned Q e a) (ri : Aligned Q e i) (rk : Aligned Q e k)
    (rb : Aligned Q e b) (rj : Aligned Q e j) :
    ∃ p q t n, am_mul Q e o i a p ∧ am_mul Q e o j b q ∧
      am_mul Q e o k p t ∧ am_mul Q e o t q n ∧ RowCycle Q e o α β γ δ E n := by
  obtain ⟨p,ai,_⟩ := am_total w ra i
  obtain ⟨q,bj,_⟩ := am_total w rb j
  obtain ⟨t,pk,_⟩ := am_total w (am_closed w ai ri) k
  have rt := am_closed w pk rk
  obtain ⟨u,tb,_⟩ := am_total w rt b
  obtain ⟨n,tq,_⟩ := am_total w rt q
  exact ⟨p,q,t,n,aq_comm w ai ri,aq_comm w bj rj,aq_comm w pk rk,tq,
    u,j,⟨t,b,⟨p,k,⟨a,i,ac,ca,ai⟩,ab,pk⟩,bd,tb⟩,da,am_compose w tb bj tq⟩

/-- Only the three cancelling factors need be live. The denominator
    test remains explicit, so this identifies the full quotient graph. -/
theorem row_quotient (w : rw_marked Q e o f M D P)
    (axis : ∀ i j z, E i j z → Aligned Q e z)
    (ac : E α γ a) (bd : E β δ b) (ad : E α δ c) (bc : E β γ d)
    (ca : E γ α i) (da : E δ α j) (ab : E α β k)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o) (nk : ¬ SameRow Q k o) :
    ∃ x y, RowCycle Q e o α β γ δ E x ∧ RowCycle Q e o α β δ γ E y ∧
      ∀ r, CrossFraction Q e o a b c d r ↔ ¬ SameRow Q y o ∧ am_mul Q e o r y x := by
  have ri := axis _ _ _ ca
  have rj := axis _ _ _ da
  have rk := axis _ _ _ ab
  obtain ⟨p,q,t,x,ip,jq,kt,tx,left⟩ :=
    row_product w ac ca ab bd da (axis _ _ _ ac) ri rk (axis _ _ _ bd) rj
  obtain ⟨u,v,h,y,ju,iv,kh,hy,right⟩ :=
    row_product w ad da ab bc ca (axis _ _ _ ad) rj rk (axis _ _ _ bc) ri
  obtain ⟨m,ij,_⟩ := am_total w ri j
  refine ⟨x,y,left,right,?_⟩
  intro r
  exact (fraction_scale w ij (aq_comm w ij rj) (aq_live w ij ni nj) ip jq ju iv
    (axis _ _ _ ac) (axis _ _ _ ad)).trans
    ((fraction_scale w (am_one_right w rk) (am_one_right w rk) nk kt
      am_one_left kh am_one_left (am_closed w ip (axis _ _ _ ac))
      (am_closed w ju (axis _ _ _ ad))).trans (fraction_at w tx hy))

/-- Four-point residual invariant. Both signed forms use the same two raw
    closed walks, also after any independent live rescaling of the lifts. -/
theorem row_gram (w : rw_marked Q e o f M D P) (sign : Bool)
    (Y : ι → X × X) (α β γ δ : ι) (ha : ∀ i, Aligned Q e (Y i).1)
    (live13 : ¬ hs_form Q e o sign (Y α) (Y γ) o)
    (live14 : ¬ hs_form Q e o sign (Y α) (Y δ) o)
    (live12 : ¬ hs_form Q e o sign (Y α) (Y β) o) :
    let E (i j : ι) := hs_form Q e o sign (Y i) (Y j)
    ∃ x y, RowCycle Q e o α β γ δ E x ∧ RowCycle Q e o α β δ γ E y ∧
      (∀ r, GramCross Q e o sign (Y α) (Y β) (Y γ) (Y δ) r ↔
        ¬ SameRow Q y o ∧ am_mul Q e o r y x) ∧
      ∀ B₁ B₂ B₃ B₄ i j k l,
        ¬ SameRow Q i o → ¬ SameRow Q j o → ¬ SameRow Q k o → ¬ SameRow Q l o →
        hs_smul Q e o i (Y α) B₁ → hs_smul Q e o j (Y β) B₂ →
        hs_smul Q e o k (Y γ) B₃ → hs_smul Q e o l (Y δ) B₄ →
        ∀ r, GramCross Q e o sign B₁ B₂ B₃ B₄ r ↔
          ¬ SameRow Q y o ∧ am_mul Q e o r y x := by
  intro E
  have get (m n : ι) : ∃ z, E m n z := hs_total w sign (ha m) (ha n) (Y m).2 (Y n).2
  obtain ⟨a,ac⟩ := get α γ
  obtain ⟨b,bd⟩ := get β δ
  obtain ⟨c,ad⟩ := get α δ
  obtain ⟨d,bc⟩ := get β γ
  obtain ⟨i,ca⟩ := get γ α
  obtain ⟨j,da⟩ := get δ α
  obtain ⟨k,ab⟩ := get α β
  obtain ⟨x,y,left,right,eq⟩ := row_quotient (E:=E) w (fun _ _ _ h => hs_axis w h)
    ac bd ad bc ca da ab
    (fun z => live13 (hs_swap w ((hs_zero w ca).mp z) am_star_zero))
    (fun z => live14 (hs_swap w ((hs_zero w da).mp z) am_star_zero))
    (fun z => live12 ((hs_zero w ab).mp z))
  have read (r : X) : GramCross Q e o sign (Y α) (Y β) (Y γ) (Y δ) r ↔
      ¬ SameRow Q y o ∧ am_mul Q e o r y x :=
    (gram_at (A₁:=Y α) (A₂:=Y β) (A₃:=Y γ) (A₄:=Y δ) w ac bd ad bc).trans (eq r)
  refine ⟨x,y,left,right,read,?_⟩
  intro B₁ B₂ B₃ B₄ i j k l ni nj nk nl one two three four r
  exact (gram_scale (A₁:=Y α) (A₂:=Y β) (A₃:=Y γ) (A₄:=Y δ)
    (B₁:=B₁) (B₂:=B₂) (B₃:=B₃) (B₄:=B₄) w (ha α) (ha β) (ha γ) (ha δ)
    ni nj nk nl one two three four).symm.trans (read r)

/-- Outgoing height normalization divides the first and third readings
    by the same diagonal, and the second and fourth by the other. -/
theorem row_edges (w : rw_marked Q e o f M D P)
    (ac : CycleEdge Q e o sign A₁ A₃ a) (bd : CycleEdge Q e o sign A₂ A₄ b)
    (ad : CycleEdge Q e o sign A₁ A₄ c) (bc : CycleEdge Q e o sign A₂ A₃ d) (r : X) :
    GramCross Q e o sign A₁ A₂ A₃ A₄ r ↔ CrossFraction Q e o a b c d r := by
  obtain ⟨i,p,aa,x,ni,_,ai⟩ := ac
  obtain ⟨j,q,bb,y,nj,_,bj⟩ := bd
  obtain ⟨_,t,aa',z,_,_,ci⟩ := ad
  obtain ⟨_,u,bb',v,_,_,dj⟩ := bc
  have ri := hs_axis w aa
  have rj := hs_axis w bb
  obtain ⟨m,ij,_⟩ := am_total w ri j
  have it' := aq_comm w (am_move w ci am_refl (hs_unique w aa' aa) am_refl) ri
  have ju := aq_comm w (am_move w dj am_refl (hs_unique w bb' bb) am_refl) rj
  exact (gram_at w x y z v).trans (fraction_scale w ij ij (aq_live w ij ni nj)
    (aq_comm w ai ri) (aq_comm w bj rj) it' ju (ad_axis w ai) (ad_axis w ci)).symm

/-- The same ratio is read on the two invariant CycleProducts. Only
    visited entries and their outgoing diagonals must be live. -/
theorem row_normalized (w : rw_marked Q e o f M D P) (sign : Bool)
    (Y : ι → X × X) (α β γ δ : ι) (ha : ∀ i, Aligned Q e (Y i).1)
    (live11 : ¬ hs_form Q e o sign (Y α) (Y α) o)
    (live22 : ¬ hs_form Q e o sign (Y β) (Y β) o)
    (live33 : ¬ hs_form Q e o sign (Y γ) (Y γ) o)
    (live44 : ¬ hs_form Q e o sign (Y δ) (Y δ) o)
    (live12 : ¬ hs_form Q e o sign (Y α) (Y β) o)
    (live13 : ¬ hs_form Q e o sign (Y α) (Y γ) o)
    (live14 : ¬ hs_form Q e o sign (Y α) (Y δ) o)
    (live23 : ¬ hs_form Q e o sign (Y β) (Y γ) o)
    (live24 : ¬ hs_form Q e o sign (Y β) (Y δ) o) :
    ∃ x y, CycleProduct Q e o sign Y (RowCycle Q e o α β γ δ) x ∧
      CycleProduct Q e o sign Y (RowCycle Q e o α β δ γ) y ∧
      ¬ SameRow Q x o ∧ ¬ SameRow Q y o ∧
      ∀ r, GramCross Q e o sign (Y α) (Y β) (Y γ) (Y δ) r ↔ am_mul Q e o r y x := by
  let E (i j : ι) := CycleEdge Q e o sign (Y i) (Y j)
  have get (i j : ι) (di : ¬ hs_form Q e o sign (Y i) (Y i) o)
      (ij : ¬ hs_form Q e o sign (Y i) (Y j) o) : ∃ a, E i j a :=
    (cycle_edge_domain w (sign:=sign) (A₁:=Y i) (A₂:=Y j) (ha i) (ha j)).mpr ⟨di,ij⟩
  obtain ⟨a,ac⟩ := get α γ live11 live13
  obtain ⟨b,bd⟩ := get β δ live22 live24
  obtain ⟨c,ad⟩ := get α δ live11 live14
  obtain ⟨d,bc⟩ := get β γ live22 live23
  obtain ⟨i,ca⟩ := get γ α live33 (fun h => live13 (hs_swap w h am_star_zero))
  obtain ⟨j,da⟩ := get δ α live44 (fun h => live14 (hs_swap w h am_star_zero))
  obtain ⟨k,ab⟩ := get α β live11 live12
  obtain ⟨x,y,left,right,eq⟩ := row_quotient (E:=E) w
    (fun _ _ _ edge => (cycle_edge_live w edge).1) ac bd ad bc ca da ab
    (cycle_edge_live w ca).2 (cycle_edge_live w da).2 (cycle_edge_live w ab).2
  have nx := (cycle_live (A:=Y) (sign:=sign) w
    (row_word (α:=α) (β:=β) (γ:=γ) (δ:=δ)) left).2
  have ny := (cycle_live (A:=Y) (sign:=sign) w
    (row_word (α:=α) (β:=β) (γ:=δ) (δ:=γ)) right).2
  exact ⟨x,y,left,right,nx,ny,fun r => (row_edges w ac bd ad bc r).trans
    ((eq r).trans ⟨fun h => h.2,fun h => ⟨ny,h⟩⟩)⟩

/-- Once both spokes are positive, the phase of the chord is exactly
    that of its triangle. The final spoke is traversed backwards. -/
theorem row_chord (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (first : hs_form Q e o sign A₁ A₂ p) (last : hs_form Q e o sign A₁ A₃ q)
    (pp : ro_positive Q e o p) (pq : ro_positive Q e o q) :
    ∃ b s t, hs_form Q e o sign A₂ A₃ b ∧ hs_form Q e o sign A₃ A₁ q ∧
      am_mul Q e o p b s ∧ am_mul Q e o s q t ∧
      ∀ u, EndpointPhase Q e o b u ↔ EndpointPhase Q e o t u := by
  obtain ⟨b,chord⟩ := hs_total w sign (hs_args w first).2 (hs_args w last).2 A₂.2 A₃.2
  obtain ⟨s,pb,_⟩ := am_total w (hs_axis w first) b
  have rb := hs_axis w chord
  obtain ⟨t,sq,_⟩ := am_total w (am_closed w pb rb) q
  exact ⟨b,s,t,chord,hs_swap w last (ro_self w pq.1),pb,sq,
    fun _ => (positive_phase w pin pp (aq_comm w pb rb)).trans (positive_phase w pin pq sq)⟩

#print axioms RowCycle
#print axioms row_word
#print axioms row_product
#print axioms row_quotient
#print axioms row_gram
#print axioms row_edges
#print axioms row_normalized
#print axioms row_chord
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
