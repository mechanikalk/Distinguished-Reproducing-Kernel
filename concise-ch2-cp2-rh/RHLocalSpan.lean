import RHLocalRank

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
variable {H G A B U V R S N T : X → X → Prop}

/-- A single live direction always misses a nonblank point. -/
theorem local_one_misses (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (live : ¬ Origin Q k) :
    ∃ u, ¬ Origin Q u ∧ Contact.Agree Q k u o ∧ ¬ Contact.Row Q u o := by
  obtain ⟨u,ku⟩ := rot.1.left k
  have nz : ¬ Origin Q u := fun z => live ((rot.1.origin ku).mpr z)
  exact ⟨u,nz,fun t kt =>
    ⟨fun q => (rot.2 k u ku t (total_aligned_flip (frame_direction.mp kt)) (sym _ _ q)).elim,
      fun q => (zero t q).elim⟩,fun row => nz (fun t h => zero t ((row t).mp h))⟩

/-- The two scalar coefficients are obtained by reading the original
    point. Adding the resulting multiples returns its entire row. -/
theorem local_span (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) (x : X) :
    ∃ a b u v z, RawRead Q e e x a ∧ RawRead Q e f x b ∧
      am_mul Q e o a e u ∧ am_mul Q e o b f v ∧ IntrinsicSum Q u v z ∧
      Contact.Row Q z x ∧
      (∀ i j, RawRead Q e e x i → RawRead Q e f x j → Contact.Row Q a i ∧ Contact.Row Q b j) := by
  obtain ⟨run,read⟩ := (raw_whole sym loop).mp whole
  obtain ⟨a,xa⟩ := read e x
  obtain ⟨b,xb⟩ := read f x
  obtain ⟨ff,ee,fo,eo⟩ := early_orthogonal sym loop zero rot whole ((rot.1.edge fe fe).mpr loop) fe
  obtain ⟨u,v,z,au,bv,sum,za,zb⟩ :=
    early_synthesis sym loop zero rot fe whole cover both slide oe ⟨ee,ff,eo,fo⟩ xa.1 xb.1
  have first := raw_agree sym loop run (raw_chain za.2.1 (raw_flip xa.2.1))
  have second := early_transverse_agree sym loop rot fe run (raw_chain zb.2.1 (raw_flip xb.2.1))
  exact ⟨a,b,u,v,z,xa,xb,au,bv,sum,both _ _ first ((frame_directional sym).mpr second),
    fun _ _ l r => ⟨raw_unique sym loop run xa l,raw_unique sym loop run xb r⟩⟩

/-- Starting at the unit there is no proper subset closed under the
    perpendicular turn, paired scalings and intrinsic sums. Even the
    blank is generated, by adding the unit to its half-turn. -/
theorem local_generated (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (turn : ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n)
    (C : X → Prop) (seed : C e)
    (move : ∀ x y, R x y → C x → C y)
    (scale : ∀ H G, Contact.Paired Q H G → ∀ x y, H x y → C x → C y)
    (plus : ∀ x y z, IntrinsicSum Q x y z → C x → C y → C z) : ∀ x, C x := by
  obtain ⟨H,i,n,b,p,ei,step,nb,be,ne⟩ := turn
  have run := ((raw_whole sym loop).mp whole).1
  have off : ¬ ∀ t, Contact.A Q e t := fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  have rows {x y} (s : C x) (r : SameRow Q x y) : C y := by
    obtain ⟨_,q,sat⟩ := ge_saturate (sc_refl Q)
    exact scale _ _ (repeat_paired.mpr q) x y (sat x x y rfl r) s
  have cn := scale H H p i n step (scale H H p e i ei seed)
  have co := plus e n o (early_half sym loop zero rot fe whole cover both slide oe
    p ei step nb be ne ei step) seed cn
  have image {x a u} (s : C x) (h : am_mul Q e o a x u) : C u := by
    rcases (early_action sym loop run zero off).mp h with ⟨_,z⟩|⟨_,_,q,_,xu⟩
    · exact rows co (fun t => ⟨fun r => (zero t r).elim,fun r => (z t r).elim⟩)
    exact scale _ _ (repeat_paired.mpr q) x u xu s
  obtain ⟨k,kf⟩ := rot.1.right f
  have ek := (cover k).resolve_left (fun ⟨t,ft,kt⟩ => hs_perp_line rot kf (rw_align ft) kt)
  have ck := image seed (early_scale_mark sym loop run zero off (frame_direction.mpr ek)).1
  have cf := move k f kf ck
  intro x
  obtain ⟨_,_,u,v,z,_,_,au,bv,sum,zx,_⟩ := local_span sym loop zero rot fe whole cover both slide oe x
  exact rows (plus u v z sum (image seed au) (image cf bv)) zx

#print axioms local_one_misses
#print axioms local_span
#print axioms local_generated
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
