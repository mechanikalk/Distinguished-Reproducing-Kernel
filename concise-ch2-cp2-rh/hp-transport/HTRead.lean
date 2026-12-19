import HPReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

variable {A B C E G J N P' S : X × (α → X)}
variable {U V W Y Z : (X × (α → X)) × (X × (α → X))}

/-- Read a pair of tables at two arbitrary scalar multiples. Keeping
    the scalar beside the table avoids choosing one name per entry. -/
def HTRead (Q : X → X → Prop) (e o : X) {α : Type}
    (F : (α → X → Prop) → X → Prop) (A B : X × (α → X)) (t : X) : Prop :=
  ∃ m c k, F (fun j => ap_value Q e o (A.2 j) (B.2 j)) m ∧
    am_star Q e o B.1 c ∧ am_mul Q e o A.1 c k ∧ am_mul Q e o k m t

theorem ht_read_total (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ra : Aligned Q e A.1) (rb : Aligned Q e B.1) :
    ∃ t, HTRead Q e o F A B t := by
  obtain ⟨m,xy⟩ := index_total (u':=fun j => ap_value Q e o (A.2 j) (B.2 j)) w idx
    (fun j _ => by
      obtain ⟨m,h,_⟩ := ap_total w (A.2 j) (B.2 j)
      exact ⟨m,h⟩)
  obtain ⟨c,rc,bc,_⟩ := am_star_total w rb
  obtain ⟨k,ac,_⟩ := am_total w ra c
  obtain ⟨t,km,_⟩ := am_total w (am_closed w ac rc) m
  exact ⟨t,m,c,k,xy,bc,ac,km⟩

theorem ht_read_single (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (x : HTRead Q e o F A B a) (y : HTRead Q e o F A B b) : SameRow Q a b := by
  obtain ⟨m,c,k,one,bc,ac,km⟩ := x
  obtain ⟨n,d,h,two,bd,ad,hn⟩ := y
  have mn := index_single (u':=fun j => ap_value Q e o (A.2 j) (B.2 j))
    w idx (fun _ _ _ _ u v => ap_unique w u v) one two
  exact am_congr w km hn (am_congr w ac ad am_refl (am_star_congr w bc bd am_refl)) mn

theorem ht_read_star (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (x : HTRead Q e o F A B a) (y : HTRead Q e o F B A b) : am_star Q e o a b := by
  obtain ⟨m,c,k,one,bc,ac,km⟩ := x
  obtain ⟨n,d,h,two,ad,bd,hn⟩ := y
  have mn := hp_reverse (φ:=A.2) (ψ:=B.2) w idx one two
  have kh := ac_star_product w ad (am_star_rev w bc) ac
    (aq_comm w bd (am_star_axis w (am_star_rev w ad)))
  exact ac_star_product w kh mn km hn

theorem ht_read_axis (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (x : HTRead Q e o F A B a) : Aligned Q e a := by
  obtain ⟨m,c,k,one,_,_,km⟩ := x
  exact am_closed w km (index_axis (u':=fun j => ap_value Q e o (A.2 j) (B.2 j))
    w idx (fun _ _ _ u => u.1) one)

theorem ht_read_zero (w : rw_marked Q e o f M D P)
    (x : HTRead Q e o F A B a) (zero : SameRow Q A.1 o ∨ SameRow Q B.1 o) :
    SameRow Q a o := by
  obtain ⟨m,c,k,_,bc,ac,km⟩ := x
  exact (am_zero w km).mpr (.inl ((am_zero w ac).mpr (zero.imp_right (aq_star_zero w bc).mpr)))

/-- Scaling the input of a reading scales its result. -/
theorem ht_read_scale (w : rw_marked Q e o f M D P)
    (ha : am_mul Q e o h a b) (x : HTRead Q e o F (a,φ) B u)
    (hu : am_mul Q e o h u v) : HTRead Q e o F (b,φ) B v := by
  obtain ⟨m,c,k,one,bc,ac,km⟩ := x
  obtain ⟨l,hk,_⟩ := am_total w (ad_axis w ha) k
  exact ⟨m,c,l,one,bc,am_compose w ha ac hk,am_compose w hk km hu⟩

/-- The unit weight leaves the second slot untouched. -/
theorem ht_unit_read (mxy : F (fun j => ap_value Q e o (φ j) (ψ j)) m)
    (w : rw_marked Q e o f M D P) (am : am_mul Q e o a m t) :
    HTRead Q e o F (a,φ) (e,ψ) t :=
  ⟨m,e,a,mxy,am_star_one,am_one_right w (ad_axis w am),am⟩

#print axioms HTRead
#print axioms ht_read_total
#print axioms ht_read_single
#print axioms ht_read_star
#print axioms ht_read_axis
#print axioms ht_read_zero
#print axioms ht_read_scale
#print axioms ht_unit_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
