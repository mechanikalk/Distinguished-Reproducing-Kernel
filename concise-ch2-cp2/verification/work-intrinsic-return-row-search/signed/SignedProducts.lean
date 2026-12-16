import SignedPacket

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
variable {H J N H' J' N' : X → Prop}

/-- Products and normalized ratios on relational outputs. -/
def hs_times (Q : X → X → Prop) (e o : X) (H J : X → Prop) (r : X) :=
  ∃ i j, H i ∧ J j ∧ am_mul Q e o i j r

def hs_ratio (Q : X → X → Prop) (e o : X) (H J : X → Prop) (r : X) :=
  ∃ i j, H i ∧ J j ∧ ¬ SameRow Q j o ∧ hs_div Q e o i j r

/-- A valid reading has a scalar output, unique up to row agreement. -/
def hs_value (Q : X → X → Prop) (e : X) (H : X → Prop) :=
  ∃ r, H r ∧ Aligned Q e r ∧ ∀ s, H s → SameRow Q r s

theorem hs_value_unique (v' : hs_value Q e H) (h : H r) (g : H s) : SameRow Q r s := by
  obtain ⟨_,_,_,eq⟩ := v'
  exact am_trans (am_rev (eq _ h)) (eq _ g)

theorem hs_form_value (w : rw_marked Q e o f M D P) (sign : Bool)
    (ra : Aligned Q e A.1) (rb : Aligned Q e B.1) : hs_value Q e (hs_form Q e o sign A B) := by
  obtain ⟨i,h⟩ := hs_total w sign ra rb A.2 B.2
  exact ⟨i,h,hs_axis w h,fun _ g => hs_unique w h g⟩

theorem hs_times_value (w : rw_marked Q e o f M D P)
    (a' : hs_value Q e H) (b' : hs_value Q e J) : hs_value Q e (hs_times Q e o H J) := by
  obtain ⟨i,hi,ri,ui⟩ := a'
  obtain ⟨j,hj,rj,uj⟩ := b'
  obtain ⟨r,ij,_⟩ := am_total w ri j
  refine ⟨r,⟨i,j,hi,hj,ij⟩,am_closed w ij rj,?_⟩
  rintro s ⟨_,_,hk,hl,kl⟩
  exact am_congr w ij kl (ui _ hk) (uj _ hl)

theorem hs_ratio_value (w : rw_marked Q e o f M D P)
    (a' : hs_value Q e H) (b' : hs_value Q e J)
    (live : ∀ j, J j → ¬ SameRow Q j o) : hs_value Q e (hs_ratio Q e o H J) := by
  obtain ⟨i,hi,ri,ui⟩ := a'
  obtain ⟨j,hj,rj,uj⟩ := b'
  obtain ⟨r,div,rr⟩ := hs_div_total w ri rj
  refine ⟨r,⟨i,j,hi,hj,live j hj,div⟩,rr,?_⟩
  rintro s ⟨_,_,hk,hl,_,frac⟩
  exact hs_div_unique w div frac (ui _ hk) (uj _ hl)

theorem hs_times_live (w : rw_marked Q e o f M D P)
    (ha : ∀ i, H i → ¬ SameRow Q i o) (hb : ∀ j, J j → ¬ SameRow Q j o) :
    ∀ r, hs_times Q e o H J r → ¬ SameRow Q r o := by
  rintro _ ⟨i,j,hi,hj,ij⟩
  exact aq_live w ij (ha i hi) (hb j hj)

theorem hs_form_live (w : rw_marked Q e o f M D P)
    (h : ¬ hs_form Q e o sign A B o) : ∀ i, hs_form Q e o sign A B i → ¬ SameRow Q i o :=
  fun _ ab z' => h ((hs_zero w ab).mp z')

/-- A conjugate reading can always be obtained, with no selection of
    representative names across the whole plane. -/
def hs_conjugates (Q : X → X → Prop) (e o : X) (H J : X → Prop) :=
  ∀ i, H i → ∃ j, J j ∧ am_star Q e o i j

theorem hs_form_star (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R) (au : R A U) (bv : R B V) :
    hs_conjugates Q e o (hs_form Q e o sign A B) (hs_form Q e o sign U V) := by
  intro i ab
  obtain ⟨j,_,ij,_⟩ := am_star_total w (hs_axis w ab)
  exact ⟨j,(law bv au j).mp (hs_swap w ab ij),ij⟩

theorem hs_times_star (w : rw_marked Q e o f M D P)
    (h : hs_conjugates Q e o H H') (g : hs_conjugates Q e o J J') :
    hs_conjugates Q e o (hs_times Q e o H J) (hs_times Q e o H' J') := by
  rintro _ ⟨i,j,hi,hj,ij⟩
  obtain ⟨k,hk,ik⟩ := h i hi
  obtain ⟨l,hl,jl⟩ := g j hj
  obtain ⟨s,kl,_⟩ := am_total w (am_star_axis w (am_star_rev w ik)) l
  exact ⟨s,⟨k,l,hk,hl,kl⟩,ac_star_product w ik jl ij kl⟩

theorem hs_ratio_star (w : rw_marked Q e o f M D P)
    (h : hs_conjugates Q e o H H') (g : hs_conjugates Q e o J J') :
    hs_conjugates Q e o (hs_ratio Q e o H J) (hs_ratio Q e o H' J') := by
  rintro _ ⟨i,j,hi,hj,nj,t,jt,it⟩
  obtain ⟨k,hk,ik⟩ := h i hi
  obtain ⟨l,hl,jl⟩ := g j hj
  obtain ⟨u,lu⟩ := ac_recip_total w (am_star_axis w (am_star_rev w jl))
  obtain ⟨s,ku,_⟩ := am_total w (am_star_axis w (am_star_rev w ik)) u
  exact ⟨s,⟨k,l,hk,hl,fun z' => nj ((aq_star_zero w jl).mp z'),u,lu,ku⟩,
    ac_star_product w ik (ac_star_recip w jl jt lu) it ku⟩

#print axioms hs_times
#print axioms hs_ratio
#print axioms hs_value
#print axioms hs_value_unique
#print axioms hs_form_value
#print axioms hs_times_value
#print axioms hs_ratio_value
#print axioms hs_times_live
#print axioms hs_form_live
#print axioms hs_conjugates
#print axioms hs_form_star
#print axioms hs_times_star
#print axioms hs_ratio_star
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
