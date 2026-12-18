import RHBasedTriangles
import RHNormalize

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
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

/-- The positive square root at a vertex is read from its own table. -/
def DiagonalRoot (Q : X → X → Prop) (e o : X) {ι : Type}
    (U : ι → ι → X → Prop) (α : ι) (p : X) :=
  ∃ d, U α α d ∧ ro_positive Q e o p ∧ am_mul Q e o p p d

def Amplitude (Q : X → X → Prop) (e o : X) {ι : Type}
    (U : ι → ι → X → Prop) (α β : ι) (x : X) :=
  ∃ p q t a, DiagonalRoot Q e o U α p ∧ DiagonalRoot Q e o U β q ∧
    am_mul Q e o p q t ∧ U α β a ∧ am_mul Q e o x t a

theorem diagonal_root (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pos : ∃ d, U α α d ∧ ro_positive Q e o d) :
    ∃ p, DiagonalRoot Q e o U α p := by
  obtain ⟨d,hd,⟨t,tt,sq⟩,nd⟩ := pos
  have nt := fun h => nd ((am_zero w sq).mpr (.inl h))
  obtain ⟨p,_,pp,prod,_⟩ := normalize w pin (ad_axis w sq) nt ⟨t,tt,sq⟩
  exact ⟨p,d,hd,pp,prod⟩

theorem diagonal_live (w : rw_marked Q e o f M D P)
    (h : DiagonalRoot Q e o U α p) : Aligned Q e p ∧ ¬ SameRow Q p o := by
  obtain ⟨_,_,pp,sq⟩ := h
  exact ⟨ad_axis w sq,pp.2⟩

theorem diagonal_unique (w : rw_marked Q e o f M D P)
    (single : ∀ i j a b, U i j a → U i j b → SameRow Q a b)
    (h : DiagonalRoot Q e o U α p) (g : DiagonalRoot Q e o U α q) : SameRow Q p q := by
  obtain ⟨_,hd,pp,sq⟩ := h
  obtain ⟨_,ht,pq,tt⟩ := g
  exact (rr_square_split w (am_move w sq am_refl am_refl (single _ _ _ _ hd ht)) tt).resolve_right
    (fun z => pp.2 (ro_proper w pp.1 pq.1 z).1)

theorem amplitude_product (w : rw_marked Q e o f M D P)
    (single : ∀ i j a b, U i j a → U i j b → SameRow Q a b)
    (h : Amplitude Q e o U α β x) (hp : DiagonalRoot Q e o U α p)
    (hq : DiagonalRoot Q e o U β q) (pq : am_mul Q e o p q t) :
    ∃ a, am_mul Q e o x t a ∧ U α β a := by
  obtain ⟨_,_,_,a,hr,hs,rs,ha,xa⟩ := h
  have eq := am_congr w rs pq (diagonal_unique w single hr hp) (diagonal_unique w single hs hq)
  exact ⟨a,am_move w xa am_refl eq am_refl,ha⟩

theorem amplitude_exists (w : rw_marked Q e o f M D P)
    (hp : DiagonalRoot Q e o U α p) (hq : DiagonalRoot Q e o U β q)
    (ha : U α β a) (ra : Aligned Q e a) : ∃ x, Amplitude Q e o U α β x ∧ Aligned Q e x := by
  obtain ⟨rp,np⟩ := diagonal_live w hp
  obtain ⟨rq,nq⟩ := diagonal_live w hq
  obtain ⟨t,pq,_⟩ := am_total w rp q
  obtain ⟨x,xt⟩ := ap_divide w (am_closed w pq rq) ra (aq_live w pq np nq)
  exact ⟨x,⟨p,q,t,a,hp,hq,pq,ha,xt⟩,ad_axis w xt⟩

/-- The product of the two-endpoint denominators equals the product
    of the original diagonals, with multiplicities. -/
theorem root_product (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α F) (single : ∀ i j a b, U i j a → U i j b → SameRow Q a b)
    (pos : ∀ i, ∃ d, U i i d ∧ ro_positive Q e o d)
    (h : F (fun i _ => U i i) d) :
    ∃ r, F (fun i _ => DiagonalRoot Q e o U i) r ∧ F (fun _ j => DiagonalRoot Q e o U j) r ∧
      am_mul Q e o r r d ∧ ¬ SameRow Q d o := by
  let W' := DiagonalRoot Q e o U
  have total := fun i => diagonal_root w pin (pos i)
  obtain ⟨r,hr,rr⟩ := word_lift (U:=fun i _ => U i i) (V:=fun i _ => W' i) w path (by
    intro i _ _ _
    obtain ⟨p,hp⟩ := total i
    exact ⟨p,hp,(diagonal_live w hp).1⟩) h
  have back := reindex_product (W:=W') w pin path total (fun _ _ => diagonal_live w)
    (fun _ _ _ => diagonal_unique w single) hr
  have nr := word_product (U:=fun i _ => W' i) path (fun a => ¬ SameRow Q a o)
    (fun _ _ _ ha => (diagonal_live w ha).2) (fun _ _ _ na nb p => aq_live w p na nb) hr
  obtain ⟨_,_,s,rs,hs⟩ := word_zip (U:=fun i _ => W' i) (V:=fun i _ => W' i)
    (Z:=fun i _ => U i i) w path (by
      intro i _ p q hp hq
      have eq := diagonal_unique w single hp hq
      obtain ⟨a,ha,_,pp⟩ := hp
      exact ⟨ad_axis w pp,(diagonal_live w hq).1,a,am_move w pp am_refl eq am_refl,ha⟩) hr hr
  have eq := word_single (U:=fun i _ => U i i) w path (fun i _ => single i i) hs h
  have rd := am_move w rs am_refl am_refl eq
  exact ⟨r,hr,back,rd,aq_live w rd nr nr⟩

#print axioms DiagonalRoot
#print axioms Amplitude
#print axioms diagonal_root
#print axioms diagonal_live
#print axioms diagonal_unique
#print axioms amplitude_product
#print axioms amplitude_exists
#print axioms root_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
