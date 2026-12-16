import RangeCube

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

/-- Reflection of a comparison by any positive power on the norm cone.
    Only the upper base must be nonzero. -/
theorem power_order_reflect (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (su : SquareValue Q e f u) (sv : SquareValue Q e f v) (nv : ¬ Origin Q v)
    (hi : 1 ≤ i) (hu : Power Q e f u i a) (hv : Power Q e f v i b)
    (le : NormBelow Q e f a b) : NormBelow Q e f u v := by
  have cent : NormsCentral Q e f := unit_central ab
  have ru := (norm_square_fixed p su).1
  have rv := (norm_square_fixed p sv).1
  obtain ⟨r,rr,nr,vr,rv',_⟩ := p.two_sided_inverse rv nv
  have sr := square_inverse p cent sv vr
  obtain ⟨s,hr,rs,_⟩ := powers p rr i
  obtain ⟨z,ur⟩ := p.product ru rr
  have sz := square_product p cent su sr ur
  obtain ⟨c,as'⟩ := p.product (norm_square_fixed p (rational_nonnegative p ab su hu)).1 rs
  obtain ⟨d,bs⟩ := p.product (norm_square_fixed p (rational_nonnegative p ab sv hv)).1 rs
  have he (n : Nat) : Power Q e f e n e := by
    induction n with
    | zero => exact ⟨.inl rfl,rfl⟩
    | succ n ih => exact ⟨e,ih,p.unit_left (.inl rfl)⟩
  obtain ⟨_,_,_,only⟩ := powers p (d:=e) (.inl rfl) i
  have de := (only d (rational_product p ab rv' hv hr bs)).trans (only e (he i)).symm
  subst d
  have ce := norm_mul p cent (rational_nonnegative p ab sr hr) (ab as') (ab bs) le
  have ze := rational_reflect p anc ab sz hi (rational_product p ab (ab ur) hu hr as') ce
  exact (norm_mul_iff p cent sr nr (ab ur) rv').mp ze

theorem cube_power (p : Spine Q e f o) (ca : Cube Q e a x) : Power Q e f a 3 x := by
  obtain ⟨b,aa,ba⟩ := ca
  have mul := p.incidence.projective_times p.moves
  have sq := (mul _ _ _).mp aa
  have ra := (product_axes sq).1
  exact ⟨b,⟨a,⟨e,⟨ra,rfl⟩,p.unit_left ra⟩,sq⟩,(mul _ _ _).mp ba⟩

theorem cube_order (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (su : SquareValue Q e f u) (sv : SquareValue Q e f v) (nv : ¬ Origin Q v)
    (cu : Cube Q e u a) (cv : Cube Q e v b) :
    NormBelow Q e f a b ↔ NormBelow Q e f u v :=
  ⟨power_order_reflect p anc ab su sv nv (Nat.succ_le_succ (Nat.zero_le 2))
    (cube_power p cu) (cube_power p cv), fun le => cube_monotone p anc ab su sv le cu cv⟩

/-- Recover the order on arbitrary squared radii from the order on the
    returned diagonal. Neither point is required to be a mark. -/
theorem diagonal_order (law : ReturnsAt K e f o)
    (xx : Projective.pairing (Links K) e x x u) (yy : Projective.pairing (Links K) e y y v)
    (kx : K x x a) (ky : K y y b) :
    NormBelow (Links K) e f a b ↔ NormBelow (Links K) e f u v := by
  obtain ⟨p,anc,ab,ag⟩ := Release.geometry law
  obtain ⟨h,⟨u',xx',inc⟩,ch⟩ := (ag _ _ _).mp kx
  obtain ⟨k,⟨v',yy',up⟩,ck⟩ := (ag _ _ _).mp ky
  obtain rfl := pair_unique p xx xx'
  obtain rfl := pair_unique p yy yy'
  have eh := (p.incidence.projective_plus p.moves _ _ _).mp inc
  have ek := (p.incidence.projective_plus p.moves _ _ _).mp up
  have sh := square_sum p anc (unit_square p) (diagonal_square p anc xx) eh
  have sv := diagonal_square p anc yy
  have sk := square_sum p anc (unit_square p) sv ek
  have nk := norm_sum_live p (unit_square p) sv p.unit ek
  exact (cube_order p anc ab sh sk nk ch ck).trans (norm_add_iff p eh ek)

#print axioms power_order_reflect
#print axioms cube_power
#print axioms cube_order
#print axioms diagonal_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
