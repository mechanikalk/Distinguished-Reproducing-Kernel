import AbcFoldRoots

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d f' g m n q r s t u v x y z : X}
variable {A C E L N V : X}

/-- The power gap gives gz ≤ vy, hence z ≤ vq. The factorizations
    q = dE, E = bf' and t = ab let the comparison vf' ≤ Na pass to
    vq ≤ Ndt by multiplying both sides by the same count db. -/
theorem abc_fold_range (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o u g v n r) (out : AbcPoint Q e o x y z m s)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ux : rpow_at Q e o u d x) (vz : rpow_at Q e o v d z)
    (hE : rc_count Q e o E) (dE : am_mul Q e o d E q) (gq : am_mul Q e o g q y)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : am_mul Q e o a b t)
    (hf : rc_count Q e o f') (bf : am_mul Q e o b f' E)
    (hN : rc_count Q e o N) (na : am_mul Q e o N a A) (vf : am_mul Q e o v f' V)
    (small : Within Q e o V A) (Nd : am_mul Q e o N d L) (Lt : am_mul Q e o L t C) :
    Within Q e o z C := by
  obtain ⟨l,hl,ld⟩ := (rc_cases hd).resolve_left nd
  have hv := (abc_positive w base).1
  have hz := (abc_positive w out).1
  obtain ⟨hu,hg,_,ng,_,ug,_⟩ := base
  obtain ⟨hx,hy,_,_,_,xy,_⟩ := out
  obtain ⟨R,hR,vq⟩ := cd_mul w hv (count_mul w hd hE dE)
  obtain ⟨G,_,gz⟩ := cd_mul w hg hz
  obtain ⟨Y,_,vy⟩ := cd_mul w hv hy
  have GY := abc_span_gap w hy hx (an_swap w xy) hu hv hg ug hl ld ux vz
    (abc_within_self w x) (abc_within_self w z) vy gz
  have zR := (abc_order w hz hR).resolve_right fun Rz =>
    read_no_back w ((abc_dilate w hR hz hg ng (raq_cross w vq gq vy) gz).mp Rz) GY
  obtain ⟨B,hB,db⟩ := cd_mul w hd hb
  obtain ⟨J,_,vd⟩ := cd_mul w hv hd
  have VB := aq_quad w vd (aq_comm w bf (cd_axis w hf)) vf db (am_compose w vd dE vq)
  have AB := aq_quad w Nd ab na db Lt
  have hA := count_mul w hN ha na
  exact within_trans w zR (abc_mul_mono w hB hA (abc_within_self w B) small
    (aq_comm w VB (cd_axis w hB)) (aq_comm w AB (cd_axis w hB)))

#print axioms abc_fold_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
