import RHCenter

/- The scalar part of the reciprocal and adjoint returns. Scalars are
   points on the recovered axis. A mode may be any nonzero point of
   the plane. Equality of modes means agreement of contact rows. -/
set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a c d m r x y z t v : X} {K L : X → X → X → Prop}

/-- Multiplication by the recovered conjugate is adjoint to multiplication
    by c for the recovered pairing, linear in its first argument. -/
theorem adjoint_pairing (w : rw_marked Q e o f M D P) (cm : am_star Q e o c m)
    (xy : am_mul Q e o c x y) (vz : am_mul Q e o m v z) :
    ap_value Q e o y v a ↔ ap_value Q e o x z a := by
  obtain ⟨b,xv,_⟩ := ap_total w x v
  obtain ⟨p,cb,_⟩ := am_total w (am_star_axis w cm) b
  have left := ap_linear w xv xy cb
  have right := aq_second w xv (am_star_rev w cm) vz cb
  exact ⟨fun h => ap_compat w right am_refl am_refl (ap_unique w left h),
    fun h => ap_compat w left am_refl am_refl (ap_unique w right h)⟩

/-- On a nonzero mode a fixed row forces the scalar itself to be one.
    The self-pairing supplies a nonzero scalar even for an off-axis mode. -/
theorem scalar_fixed_iff (w : rw_marked Q e o f M D P) (nx : ¬ SameRow Q x o)
    (cx : am_mul Q e o c x z) : SameRow Q z x ↔ SameRow Q c e := by
  refine ⟨?_,fun ce => am_congr w cx am_one_left ce am_refl⟩
  intro zx
  obtain ⟨b,p,_⟩ := ap_total w x x
  obtain ⟨v,mul,_⟩ := am_total w (ad_axis w cx) b
  have vb := ap_unique w (ap_compat w (ap_linear w p cx mul) zx am_refl am_refl) p
  have nb : ¬ SameRow Q b o := fun h => nx ((ah_anisotropic w p).mp h)
  exact (am_cancel w nb (aq_comm w mul p.1) (am_one_right w p.1)).mpr vb

/-- The reciprocal scalar r closes the loop regardless of the norm of c. -/
theorem reciprocal_loop (w : rw_marked Q e o f M D P)
    (cr : am_mul Q e o c r e) (xy : am_mul Q e o c x y) (yt : am_mul Q e o r y t) :
    SameRow Q t x :=
  am_congr w (am_compose w (am_reverse w cr) xy yt) am_one_left am_refl am_refl

/-- The calculated adjoint closes on one nonzero mode exactly at unit norm. -/
theorem adjoint_loop_iff (w : rw_marked Q e o f M D P) (nx : ¬ SameRow Q x o)
    (cm : am_star Q e o c m) (xy : am_mul Q e o c x y) (yz : am_mul Q e o m y z) :
    SameRow Q z x ↔ am_mul Q e o c m e := by
  refine ⟨?_,fun unit => reciprocal_loop w unit xy yz⟩
  intro zx
  obtain ⟨u,mc,_⟩ := am_total w (am_star_axis w (am_star_rev w cm)) c
  have ue := (scalar_fixed_iff w nx (am_compose w mc xy yz)).mp zx
  exact am_reverse w (am_move w mc am_refl am_refl ue)

/-- Agreement of the two return readings is tested at the same input. -/
theorem adjoint_reciprocal_iff (w : rw_marked Q e o f M D P) (nx : ¬ SameRow Q x o)
    (cm : am_star Q e o c m) (cr : am_mul Q e o c r e)
    (xy : am_mul Q e o c x y) (yz : am_mul Q e o m y z) (yt : am_mul Q e o r y t) :
    SameRow Q z t ↔ am_mul Q e o c m e := by
  have tx := reciprocal_loop w cr xy yt
  have close := adjoint_loop_iff w nx cm xy yz
  exact ⟨fun zt => close.mp (am_trans zt tx),fun unit => am_trans (close.mpr unit) (am_rev tx)⟩

/-- One shared diagonal reading, on either face, detects unit norm.
    This includes the exceptional value of the reciprocal reading. -/
theorem diagonal_unit (w : rw_marked Q e o f M D P)
    (face : (∀ i j k, K i j k ↔ ac_compact Q e o i j k) ∨
      (∀ i j k, K i j k ↔ ac_partner Q e o i j k))
    (nx : ¬ SameRow Q x o) (cm : am_star Q e o c m) (xy : am_mul Q e o c x y)
    (hit : ∃ b, K x x b ∧ K y y b) : am_mul Q e o c m e := by
  obtain ⟨b,p,_⟩ := ap_total w x x
  have yb := hs_single_diagonal w face hit p
  have rm := am_star_axis w (am_star_rev w cm)
  obtain ⟨t,ct,_⟩ := am_total w (am_star_axis w cm) b
  obtain ⟨v,mv,_⟩ := am_total w rm t
  obtain ⟨u,mc,_⟩ := am_total w rm c
  have norm := aq_second w (ap_linear w p xy ct) cm xy mv
  have ub := am_compose w mc ct mv
  have nb : ¬ SameRow Q b o := fun h => nx ((ah_anisotropic w p).mp h)
  have ue := (am_cancel w nb (aq_comm w ub p.1) (am_one_right w p.1)).mpr
    (ap_unique w norm yb)
  exact am_reverse w (am_move w mc am_refl am_refl ue)

/-- A single shared reading forces preservation of every entry on both faces. -/
theorem diagonal_iff (w : rw_marked Q e o f M D P)
    (k : ∀ i j b, K i j b ↔ ac_compact Q e o i j b)
    (l : ∀ i j b, L i j b ↔ ac_partner Q e o i j b)
    (nx : ¬ SameRow Q x o) (xy : am_mul Q e o c x y) :
    ((∃ b, K x x b ∧ K y y b) ∨ (∃ b, L x x b ∧ L y y b)) ↔
      hs_central K (am_mul Q e o c) ∧ hs_central L (am_mul Q e o c) := by
  obtain ⟨_,_,cm,_⟩ := am_star_total w (ad_axis w xy)
  constructor
  · intro hit
    apply (unit_central_both w k l cm).mp
    exact hit.elim (diagonal_unit w (.inl k) nx cm xy) (diagonal_unit w (.inr l) nx cm xy)
  rintro ⟨act,_⟩
  obtain ⟨b,h,_⟩ := (ac_total w x x).1
  have entry := (k x x b).mpr h
  exact .inl ⟨b,entry,(act.1.compares xy xy b).mp entry⟩

/-- Construct the reciprocal packet and both return values from the mode
    and a nonzero scalar. No conjugate, inverse or output is supplied. -/
theorem packet (w : rw_marked Q e o f M D P)
    (k : ∀ i j b, K i j b ↔ ac_compact Q e o i j b)
    (l : ∀ i j b, L i j b ↔ ac_partner Q e o i j b)
    (rc : Aligned Q e c) (nc : ¬ SameRow Q c o) (nx : ¬ SameRow Q x o) :
    ∃ d m r y z t, am_star Q e o c m ∧ am_star Q e o d r ∧ am_mul Q e o c r e ∧
      am_mul Q e o c x y ∧ am_mul Q e o m y z ∧ am_mul Q e o r y t ∧
      SameRow Q t x ∧
      (SameRow Q z t ↔ am_mul Q e o c m e) ∧
      (SameRow Q z t ↔ hs_central K (am_mul Q e o c) ∧ hs_central L (am_mul Q e o c)) ∧
      (SameRow Q z t ↔ (∃ b, K x x b ∧ K y y b) ∨ (∃ b, L x x b ∧ L y y b)) := by
  obtain ⟨r,ar,_,_,cr,_,_,_⟩ := am_inverse w rc nc
  obtain ⟨d,_,_,dr,_⟩ := am_star_total w ar
  obtain ⟨m,am',cm,_⟩ := am_star_total w rc
  obtain ⟨y,xy,_⟩ := am_total w rc x
  obtain ⟨z,yz,_⟩ := am_total w am' y
  obtain ⟨t,yt,_⟩ := am_total w ar y
  have close := adjoint_reciprocal_iff w nx cm cr xy yz yt
  have both := close.trans (unit_central_both w k l cm)
  exact ⟨d,m,r,y,z,t,cm,dr,cr,xy,yz,yt,reciprocal_loop w cr xy yt,
    close,both,both.trans (diagonal_iff w k l nx xy).symm⟩

#print axioms adjoint_pairing
#print axioms scalar_fixed_iff
#print axioms reciprocal_loop
#print axioms adjoint_loop_iff
#print axioms adjoint_reciprocal_iff
#print axioms diagonal_unit
#print axioms diagonal_iff
#print axioms packet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
