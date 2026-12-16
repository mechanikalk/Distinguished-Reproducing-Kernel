import SignedAdd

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
section
variable {A B C F G T U V W Z : X × X × X}

/-- Coordinate conjugation on the recovered scalar rows. -/
def hp_conjugate (Q : X → X → Prop) (e o : X) (A U : X × X × X) :=
  am_star Q e o A.1 U.1 ∧ am_star Q e o A.2.1 U.2.1 ∧ am_star Q e o A.2.2 U.2.2

theorem hp_conjugate_add (w : rw_marked Q e o f M D P)
    (au : hp_conjugate Q e o A U) (bv : hp_conjugate Q e o B V)
    (ab : hp_add Q A B C) (uv : hp_add Q U V W) : hp_conjugate Q e o C W :=
  ⟨ap_star_add w au.1 bv.1 ab.1 uv.1,ap_star_add w au.2.1 bv.2.1 ab.2.1 uv.2.1,
    ap_star_add w au.2.2 bv.2.2 ab.2.2 uv.2.2⟩

theorem hp_conjugate_scale (w : rw_marked Q e o f M D P)
    (au : hp_conjugate Q e o A U) (lm : am_star Q e o l m)
    (la : hp_smul Q e o l A B) (mu : hp_smul Q e o m U V) : hp_conjugate Q e o B V :=
  ⟨ac_star_product w lm au.1 la.1 mu.1,ac_star_product w lm au.2.1 la.2.1 mu.2.1,
    ac_star_product w lm au.2.2 la.2.2 mu.2.2⟩

/-- Evaluate H(A,B) and H(conj B,conj A) using the same three products. -/
theorem hp_conjugate_pair (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (yb : hp_coords Q e o f B y)
    (uu : hp_coords Q e o f U u) (vv : hp_coords Q e o f V v)
    (au : hp_conjugate Q e o A U) (bv : hp_conjugate Q e o B V)
    (h : hs_pair Q e o sign A.1 x B.1 y r) : hs_pair Q e o sign V.1 v U.1 u r := by
  obtain ⟨i,a₀,_⟩ := am_total w xa.1.1 V.1
  obtain ⟨j,a₁,_⟩ := am_total w xa.1.2.1 V.2.1
  obtain ⟨k,a₂,_⟩ := am_total w xa.1.2.2 V.2.2
  obtain ⟨t,jk⟩ := (an_group w).reversible.toProbeSum.total j k
  obtain ⟨s,ts⟩ := hs_sign_total w sign t
  obtain ⟨p,is'⟩ := (an_group w).reversible.toProbeSum.total i s
  obtain ⟨_,af,ax⟩ := xa.2
  obtain ⟨_,bf,by'⟩ := yb.2
  obtain ⟨_,uf,uz⟩ := uu.2
  obtain ⟨_,vf,vz⟩ := vv.2
  have xy := ap_formula w ax af by' bf bv.2.1 bv.2.2 a₁ a₂ jk
  have eq := hs_unique w (show hs_pair Q e o sign A.1 x B.1 y p from
    ⟨V.1,i,t,s,bv.1,a₀,xy,ts,is'⟩) h
  have vu := ap_formula w vz vf uz uf (am_star_rev w au.2.1) (am_star_rev w au.2.2)
    (aq_comm w a₁ vv.1.2.1) (aq_comm w a₂ vv.1.2.2) jk
  exact ⟨A.1,i,t,s,am_star_rev w au.1,aq_comm w a₀ vv.1.1,vu,ts,
    (ag_rows w am_refl am_refl eq).mp is'⟩

end

variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- A point has one scalar coordinate and one plane coordinate. -/
def hs_form (Q : X → X → Prop) (e o : X) (sign : Bool) (A B : X × X) (r : X) :=
  hs_pair Q e o sign A.1 A.2 B.1 B.2 r

def hs_mirror (Q : X → X → Prop) (e o f : X) (A U : X × X) :=
  ∃ i j k l, hp_coords Q e o f (A.1,i,j) A.2 ∧ hp_coords Q e o f (U.1,k,l) U.2 ∧
    hp_conjugate Q e o (A.1,i,j) (U.1,k,l)

/-- All arguments are reversed at the same output row. -/
def hs_reversal (Q : X → X → Prop) (e o : X) (sign : Bool)
    (R : (X × X) → (X × X) → Prop) :=
  ∀ {A B U V}, R A U → R B V → ∀ r, hs_form Q e o sign A B r ↔ hs_form Q e o sign V U r

theorem hs_mirror_total (w : rw_marked Q e o f M D P) (ra : Aligned Q e A.1) :
    ∃ U, hs_mirror Q e o f A U := by
  obtain ⟨i,j,xa⟩ := hp_resolve w ra A.2
  obtain ⟨b,rb,ab,_⟩ := am_star_total w ra
  obtain ⟨k,rk,ik,_⟩ := am_star_total w xa.1.2.1
  obtain ⟨l,rl,jl,_⟩ := am_star_total w xa.1.2.2
  have ht : hp_axes Q e (b,k,l) := ⟨rb,rk,rl⟩
  obtain ⟨u,tu⟩ := hp_coords_total w ht
  exact ⟨(b,u),i,j,k,l,xa,tu,ab,ik,jl⟩

theorem hs_mirror_back (w : rw_marked Q e o f M D P) (h : hs_mirror Q e o f A U) :
    hs_mirror Q e o f U A := by
  obtain ⟨i,j,k,l,xa,tu,c⟩ := h
  exact ⟨k,l,i,j,tu,xa,am_star_rev w c.1,am_star_rev w c.2.1,am_star_rev w c.2.2⟩

theorem hs_mirror_unique (w : rw_marked Q e o f M D P)
    (h : hs_mirror Q e o f A U) (g : hs_mirror Q e o f A V) :
    SameRow Q U.1 V.1 ∧ SameRow Q U.2 V.2 := by
  obtain ⟨_,_,_,_,⟨ha,_,af,ax⟩,⟨hu,_,uf,ux⟩,c⟩ := h
  obtain ⟨_,_,_,_,⟨hb,_,bf,bx⟩,⟨hv,_,vf,vx⟩,d'⟩ := g
  have eq := (av_same w ax af ha.2.1 bx bf hb.2.1).mp am_refl
  exact ⟨am_star_congr w c.1 d'.1 am_refl,(av_same w ux uf hu.2.1 vx vf hv.2.1).mpr
    ⟨am_star_congr w c.2.1 d'.2.1 eq.1,am_star_congr w c.2.2 d'.2.2 eq.2⟩⟩

theorem hs_mirror_law (w : rw_marked Q e o f M D P) (sign : Bool) :
    hs_reversal Q e o sign (hs_mirror Q e o f) := by
  have one {A B U V : X × X} (h : hs_mirror Q e o f A U) (g : hs_mirror Q e o f B V)
      (r : X) (pair : hs_form Q e o sign A B r) : hs_form Q e o sign V U r := by
    obtain ⟨_,_,_,_,ax,ux,au⟩ := h
    obtain ⟨_,_,_,_,by',vy,bv⟩ := g
    exact hp_conjugate_pair w ax by' ux vy au bv pair
  intro A B U V h g r
  exact ⟨one h g r,one (hs_mirror_back w g) (hs_mirror_back w h) r⟩

#print axioms hp_conjugate
#print axioms hp_conjugate_add
#print axioms hp_conjugate_scale
#print axioms hp_conjugate_pair
#print axioms hs_form
#print axioms hs_mirror
#print axioms hs_reversal
#print axioms hs_mirror_total
#print axioms hs_mirror_back
#print axioms hs_mirror_unique
#print axioms hs_mirror_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
