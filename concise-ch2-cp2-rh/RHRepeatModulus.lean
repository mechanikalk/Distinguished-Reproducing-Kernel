import RHRepeatMirror
import RHRepeatTable
import RHShell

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
variable {K L : X → X → X → Prop} {sign : Bool}

/-- Equal cubes give equal squared magnitudes. Only the two
    self-adjoint norms are compared by the real cube theorem. -/
theorem repeat_modulus (w : rw_marked Q e o f M D P)
    (ab : am_star Q e o a b) (cd : am_star Q e o c d)
    (ax : hs_cube Q e o a x) (cx : hs_cube Q e o c x)
    (p : am_mul Q e o a b n) : am_mul Q e o c d n := by
  obtain ⟨m,q,_⟩ := am_total w (am_star_axis w cd) d
  obtain ⟨_,xx⟩ := scalar_norm w (cube_input w ax).2
  have mn := hs_real_cube w (ro_self w (rr_norm w cd q)) (ro_self w (rr_norm w ab p))
    (norm_cube w ⟨d,cd,q⟩ cx xx) (norm_cube w ⟨b,ab,p⟩ ax xx)
  exact am_move w q am_refl am_refl mn

/-- Undo the common reciprocal, including a zero output, and keep
    the same cube name for the two unshifted denominators. -/
theorem repeat_denominators (w : rw_marked Q e o f M D P)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : L x y z) (uv : L u v z) :
    ∃ a b t, hs_pair Q e o false e x e y a ∧ hs_pair Q e o false e u e v b ∧
      hs_cube Q e o a t ∧ hs_cube Q e o b t := by
  obtain ⟨a,t,h,at',tz⟩ := (hs_partner w).mp ((l' _ _ _).mp xy)
  obtain ⟨b,r,g,⟨j,bb,bj⟩,rz⟩ := (hs_partner w).mp ((l' _ _ _).mp uv)
  have rt := ac_recip_unique w (hs_inverse_flip w rz) (hs_inverse_flip w tz) am_refl
  exact ⟨a,b,t,h,g,at',j,bb,am_move w bj am_refl am_refl rt⟩

/-- Reversing either cell exchanges the two factors of its squared
    magnitude. Hence the orientation in the report can be forgotten. -/
theorem repeat_face (w : rw_marked Q e o f M D P)
    (read : ∀ x y u v z, K x y z → K u v z →
      ∃ i j r, hs_pair Q e o sign e x e y i ∧ hs_pair Q e o sign e u e v j ∧
        hs_cube Q e o i r ∧ hs_cube Q e o j r)
    (xy : hs_pair Q e o sign e x e y a) (yx : hs_pair Q e o sign e y e x b)
    (uv : hs_pair Q e o sign e u e v c) (vu : hs_pair Q e o sign e v e u d)
    (echo : Contact.Echo K x y u v) (p : am_mul Q e o a b n) :
    am_mul Q e o c d n := by
  obtain ⟨z,xz,report⟩ := echo
  have step {r s i j : X} (rs : hs_pair Q e o sign e r e s i)
      (sr : hs_pair Q e o sign e s e r j) (h : K r s z) : am_mul Q e o i j n := by
    obtain ⟨k,l,_,xk,rl,kt,lt⟩ := read x y r s z xz h
    have ak := hs_unique w xy xk
    have il := hs_unique w rs rl
    have lj := repeat_modulus w (hs_adjoint w xk yx) (hs_adjoint w rl sr)
      kt lt (am_move w p ak am_refl am_refl)
    exact am_move w lj (am_rev il) am_refl am_refl
  rcases report with h|h
  · exact step uv vu h
  exact aq_comm w (step vu uv h) (hs_axis w uv)

/-- Both affine forms come from a single pairing. Their sum is two. -/
theorem repeat_shifts (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (xy : ap_value Q e o x y a) :
    ∃ i j, hs_pair Q e o true e x e y i ∧ hs_pair Q e o false e x e y j ∧
      IntrinsicSum Q e a i ∧ IntrinsicSum Q i j t := by
  have g := an_group w
  obtain ⟨b,ab,_⟩ := g.inverse a
  obtain ⟨i,ea⟩ := g.reversible.toProbeSum.total e a
  obtain ⟨j,eb⟩ := g.reversible.toProbeSum.total e b
  exact ⟨i,j,(hs_affine w).mpr ⟨a,a,xy,am_refl,ea⟩,
    (hs_affine w).mpr ⟨a,b,xy,ab,eb⟩,ea,
    raq_medial w two ab ea eb (g.reversible.toProbeSum.zero g.origin t).2⟩

#print axioms repeat_modulus
#print axioms repeat_denominators
#print axioms repeat_face
#print axioms repeat_shifts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
