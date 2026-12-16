import SignedInterior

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

/-- Three affine points, with the origin first. -/
def hs_triad (e o x y : X) : Fin 3 → X × X :=
  fun i => Fin.cases (motive := fun _ => X × X) (e,o)
    (fun j => Fin.cases (motive := fun _ => X × X) (e,x) (fun _ => (e,y)) j) i

theorem hs_triad_all {R : (X × X) → (X × X) → Prop}
    (ho : R (e,o) (e,o)) (hx : R (e,x) (e,x)) (hy : R (e,y) (e,z)) :
    ∀ i, R (hs_triad e o x y i) (hs_triad e o x z i) := by
  let test := fun i => R (hs_triad e o x y i) (hs_triad e o x z i)
  have tail : ∀ j : Fin 2, test j.succ :=
    fun j => Fin.cases (motive := fun t => test t.succ) hx (fun _ => hy) j
  exact fun i => Fin.cases (motive := test) ho tail i

theorem hs_triad_valid (e o x y : X) : ∀ i, Aligned Q e (hs_triad e o x y i).1 :=
  hs_triad_all (R := fun A _ => Aligned Q e A.1) (e := e) (o := o)
    (x := x) (y := y) (z := y) am_unit am_unit am_unit

/-- On the affine triangle based at zero the numerator is just the
    oriented edge. Its nonreal part survives the real denominator. -/
theorem hs_phase_gap (w : rw_marked Q e o f M D P) (sign : Bool)
    (hx : rball Q e o x) (hy : rball Q e o y)
    (sx : am_star Q e o x x) (yz : am_star Q e o y z)
    (gap : ∀ r s, hs_pair Q e o sign e x e y r → hs_pair Q e o sign e y e x s →
      ¬ SameRow Q r s) :
    ∃ q t, hs_omega Q e o sign (e,o) (e,x) (e,y) q ∧
      hs_omega Q e o sign (e,o) (e,x) (e,z) t ∧ am_star Q e o q t ∧ ¬ SameRow Q q t := by
  obtain ⟨a,xx⟩ := hs_total w sign am_unit am_unit x x
  obtain ⟨b,yy⟩ := hs_total w sign am_unit am_unit y y
  obtain ⟨r,xy⟩ := hs_total w sign am_unit am_unit x y
  obtain ⟨s,yx⟩ := hs_total w sign am_unit am_unit y x
  obtain ⟨d,ab,_⟩ := am_total w (hs_axis w xx) b
  have dd := ac_star_product w (hs_adjoint w xx xx) (hs_adjoint w yy yy) ab ab
  have rd := am_star_axis w dd
  have nd := aq_live w ab (fun h => hs_affine_live w sign hx ((hs_zero w xx).mp h))
    (fun h => hs_affine_live w sign hy ((hs_zero w yy).mp h))
  obtain ⟨q,div,_⟩ := hs_div_total w (hs_axis w xy) rd
  have yo := hs_swap w (hs_from_origin w sign y) am_star_one
  have h : hs_omega Q e o sign (e,o) (e,x) (e,y) q :=
    ⟨r,d,⟨r,e,⟨e,r,hs_from_origin w sign x,xy,am_one_left⟩,yo,am_one_right w (hs_axis w xy)⟩,
      ⟨a,b,⟨e,a,hs_from_origin w sign o,xx,am_one_left⟩,yy,ab⟩,nd,div⟩
  obtain ⟨t,g,qt⟩ := hs_omega_star w (hs_mirror_law w sign) (hs_scalar_mirror w am_star_zero)
    (hs_scalar_mirror w sx) (hs_scalar_mirror w yz) q h
  refine ⟨q,t,h,g,qt,?_⟩
  intro eq
  have qq := am_star_move w qt am_refl (am_rev eq)
  have qd := (hs_div_exact w rd nd).mp div
  exact gap r s xy yx (am_star_congr w (ac_star_product w qq dd qd qd)
    (hs_adjoint w xy yx) am_refl)

/-- The same two point families serve both signatures. Every packet of
    diagonal and paired rows is shared, even with the names fixed. -/
theorem hs_shared_packets (w : rw_marked Q e o f M D P) :
    ∃ x y z, IntrinsicSum Q x x e ∧ rball Q e o x ∧ rball Q e o y ∧ rball Q e o z ∧
      am_star Q e o x x ∧ am_star Q e o y z ∧
      (∃ a b, ap_value Q e o x y a ∧ ap_value Q e o y x b ∧ IntrinsicSum Q a b o ∧
        ¬ SameRow Q a b) ∧
      ∀ sign, (∀ diag prod, hs_packet Q e o sign (hs_triad e o x y) diag prod ↔
        hs_packet Q e o sign (hs_triad e o x z) diag prod) ∧
      (∃ q t, hs_omega Q e o sign (e,o) (e,x) (e,y) q ∧
        hs_omega Q e o sign (e,o) (e,x) (e,z) t ∧ am_star Q e o q t ∧ ¬ SameRow Q q t) := by
  obtain ⟨x,half,sx,hx,nx⟩ := hs_interior_half w
  obtain ⟨y,z,yz,hy,hz,skew,gap⟩ := hs_turn_pair w hx nx sx
  have move := hs_triad_all (hs_scalar_mirror w am_star_zero)
    (hs_scalar_mirror w sx) (hs_scalar_mirror w yz)
  exact ⟨x,y,z,half,hx,hy,hz,sx,yz,skew,fun sign =>
    ⟨hs_packet_iff w (hs_mirror_law w sign) move,hs_phase_gap w sign hx hy sx yz (gap sign)⟩⟩

/-- Even a joint rule reading both packets cannot return a correct oriented
    triangle value on every interior input. This concerns measurements,
    with the oriented entries of the original tables left out. -/
theorem hs_no_pair_rule (w : rw_marked Q e o f M D P) (sign : Bool) :
    ¬ ∃ rule : (Fin 3 → X) → (Fin 3 → Fin 3 → X) → (Fin 3 → X) → (Fin 3 → Fin 3 → X) → X,
      ∀ x y, rball Q e o x → rball Q e o y → ∀ a b c d,
        hs_packet Q e o true (hs_triad e o x y) a b →
        hs_packet Q e o false (hs_triad e o x y) c d →
        hs_omega Q e o sign (e,o) (e,x) (e,y) (rule a b c d) := by
  rintro ⟨rule,works⟩
  obtain ⟨x,y,z,_,hx,hy,hz,_,_,_,both⟩ := hs_shared_packets w
  obtain ⟨a,b,pos⟩ := hs_packet_total w true (hs_triad e o x y) (hs_triad_valid e o x y)
  obtain ⟨c,d,neg⟩ := hs_packet_total w false (hs_triad e o x y) (hs_triad_valid e o x y)
  have h := works x y hx hy a b c d pos neg
  have g := works x z hx hz a b c d (((both true).1 a b).mp pos) (((both false).1 c d).mp neg)
  obtain ⟨_,_,left,right,_,ne⟩ := (both sign).2
  exact ne (am_trans (hs_value_unique (hs_omega_valid w left) left h)
    (hs_value_unique (hs_omega_valid w right) g right))

#print axioms hs_triad
#print axioms hs_triad_all
#print axioms hs_triad_valid
#print axioms hs_phase_gap
#print axioms hs_shared_packets
#print axioms hs_no_pair_rule
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
