import ParticleResponseReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}

/-- The response at the first report, with the second subtracted. -/
def ExchangeGap (Q : X → X → Prop) (e o u a b z : X) : Prop :=
  ∃ d, IntrinsicSum Q b d a ∧ am_mul Q e o u d z

/-- Pair x and y with the two directed responses to a and b.
    The report weights are m and n, the respective rates u and d. -/
def ExchangePair (Q : X → X → Prop) (e o m n u d x y a b z : X) : Prop :=
  ∃ A B r s p q, ExchangeGap Q e o u a b A ∧ ExchangeGap Q e o d b a B ∧
    am_mul Q e o x A r ∧ am_mul Q e o y B s ∧
    am_mul Q e o m r p ∧ am_mul Q e o n s q ∧ IntrinsicSum Q p q z

theorem particle_gap (w : rw_marked Q e o f M D₀ P)
    (ru : Aligned Q e u) (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ z, ExchangeGap Q e o u a b z ∧ Aligned Q e z ∧
      ∀ y, ExchangeGap Q e o u a b y ↔ SameRow Q y z := by
  obtain ⟨j,bj⟩ := (an_group w).reversible.onto b a
  obtain ⟨z,uj,_⟩ := am_total w ru j
  refine ⟨z,⟨j,bj,uj⟩,am_closed w uj (az_diff_axis w rb ra bj),?_⟩
  intro y
  constructor
  · rintro ⟨_,bk,uk⟩
    exact am_congr w uk uj am_refl ((an_group w).cancel bk bj am_refl)
  exact fun yz => ⟨j,bj,am_move w uj am_refl am_refl (am_rev yz)⟩

/-- Equal weighted rates let the two terms combine to g(x-y)(a-b).
    Both differences and the product may vanish. -/
theorem particle_balance_factor (w : rw_marked Q e o f M D₀ P)
    (mu : am_mul Q e o m u g) (nd : am_mul Q e o n d g)
    (ru : Aligned Q e u) (rd : Aligned Q e d)
    (rx : Aligned Q e x) (ry : Aligned Q e y) (ra : Aligned Q e a) (rb : Aligned Q e b)
    (yi : IntrinsicSum Q y i x) (bj : IntrinsicSum Q b j a)
    (ij : am_mul Q e o i j p) (gp : am_mul Q e o g p z) :
    ∀ v, ExchangePair Q e o m n u d x y a b v ↔ SameRow Q v z := by
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨A,⟨_,bh,uh⟩,_,first⟩ := particle_gap w ru ra rb
  obtain ⟨B,⟨k,ak,dk⟩,_,second⟩ := particle_gap w rd rb ra
  have uj := am_move w uh am_refl (law.cancel bh bj am_refl) am_refl
  obtain ⟨r,xA,_⟩ := am_total w rx A
  obtain ⟨s,yB,_⟩ := am_total w ry B
  obtain ⟨R,mr,_⟩ := am_total w (ad_axis w mu) r
  obtain ⟨S,ns,_⟩ := am_total w (ad_axis w nd) s
  obtain ⟨_,xj,_⟩ := am_total w rx j
  obtain ⟨_,yj,_⟩ := am_total w ry j
  obtain ⟨_,yk,_⟩ := am_total w ry k
  have left := am_compose w mu (raq_cross w xj uj xA) mr
  have right := am_compose w nd (raq_cross w yk dk yB) ns
  -- k + j = 0, so xj + yk = (x-y)j.
  have kj := az_difference w ak (zero b).2 bj
  have opp := ag_distrib w kj yk yj (am_zero_right w ry)
  have sum := an_swap w (az_rotate w opp (ad_right w law yi yj ij xj) (zero p).1)
  have total := ag_distrib w sum left right gp
  intro v
  constructor
  · rintro ⟨_,_,_,_,_,_,a',b',xa,yb,mr',ns',sum'⟩
    have rr := am_congr w xa xA am_refl ((first _).mp a')
    have ss := am_congr w yb yB am_refl ((second _).mp b')
    exact law.single ((ag_rows w (am_congr w mr' mr am_refl rr)
      (am_congr w ns' ns am_refl ss) am_refl).mp sum') total
  exact fun vz => ⟨A,B,r,s,R,S,⟨j,bj,uj⟩,⟨k,ak,dk⟩,xA,yB,mr,ns,
    (ag_rows w am_refl am_refl vz).mpr total⟩

/-- Bilinear symmetry of the exchange. Swapping the two arguments
    gives the same output row, with the same product of differences. -/
theorem particle_balance (w : rw_marked Q e o f M D₀ P)
    (mu : am_mul Q e o m u g) (nd : am_mul Q e o n d g)
    (ru : Aligned Q e u) (rd : Aligned Q e d)
    (rx : Aligned Q e x) (ry : Aligned Q e y) (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ i j p z, IntrinsicSum Q y i x ∧ IntrinsicSum Q b j a ∧
      am_mul Q e o i j p ∧ am_mul Q e o g p z ∧ Aligned Q e z ∧
      (∀ v, ExchangePair Q e o m n u d x y a b v ↔ SameRow Q v z) ∧
      ∀ v, ExchangePair Q e o m n u d a b x y v ↔ SameRow Q v z := by
  obtain ⟨i,yi⟩ := (an_group w).reversible.onto y x
  obtain ⟨j,bj⟩ := (an_group w).reversible.onto b a
  have rj := az_diff_axis w rb ra bj
  obtain ⟨p,ij,_⟩ := am_total w (az_diff_axis w ry rx yi) j
  obtain ⟨z,gp,_⟩ := am_total w (am_closed w mu ru) p
  exact ⟨i,j,p,z,yi,bj,ij,gp,am_closed w gp (am_closed w ij rj),
    particle_balance_factor w mu nd ru rd rx ry ra rb yi bj ij gp,
    particle_balance_factor w mu nd ru rd ra rb rx ry bj yi (aq_comm w ij rj) gp⟩

#print axioms ExchangeGap
#print axioms ExchangePair
#print axioms particle_gap
#print axioms particle_balance_factor
#print axioms particle_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
