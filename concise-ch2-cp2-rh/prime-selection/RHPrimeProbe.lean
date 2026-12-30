import RHPlaneFrame
import RHScalarNorm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {A B C E G H I J N U V W Y Z : X}

/-- Two readings of the selected faces in a unit frame (e,b).
    Form the probe by putting p in the perpendicular coordinate of
    both d* and d. Pair the state with the resulting point at unit height.
    All coordinates are scalar rows. -/
def PrimeProbe (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (b d p u h y : X) : Prop :=
  ∃ a x v t A B, am_star Q e o d a ∧
    FrameSum Q e o e b a p x ∧ FrameSum Q e o e b d p v ∧
    hs_decode Q e K L x v t ∧ FrameSum Q e o e b u h A ∧
    FrameSum Q e o e b t e B ∧ hs_decode Q e K L A B y

/-- The pairing in any unit frame is the sum of two products. -/
theorem probe_dot (w : rw_marked Q e o f M D P) (fr : PlaneFrame Q e o e e b)
    (A₁ : FrameSum Q e o e b u h x) (B₁ : FrameSum Q e o e b t p v)
    (ta : am_star Q e o t a) (pc : am_star Q e o p c)
    (ua : am_mul Q e o u a i) (hc : am_mul Q e o h c j)
    (ij : IntrinsicSum Q i j y) : ap_value Q e o x v y := by
  obtain ⟨xe,xb⟩ := frame_sum_read w fr A₁ (am_one_right w (ad_axis w ua))
    (am_one_right w (ad_axis w hc))
  obtain ⟨_,_,te,pb,s⟩ := B₁
  exact ah_add_right w (ah_right w xe ta te ua) (ah_right w xb pc pb hc) s ij

/-- Exact value of the probe. The prime coordinate contributes its
    norm even when the centered coordinate is nonreal or zero. -/
theorem prime_probe_value (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (fr : PlaneFrame Q e o e e b)
    (dd : am_mul Q e o d d z) (pn : NormAt Q e o p n)
    (zn : IntrinsicSum Q z n t) (ut : am_mul Q e o u t r)
    (rh : Aligned Q e h) (out : IntrinsicSum Q r h y) :
    PrimeProbe Q e o K L b d p u h v ↔ SameRow Q v y := by
  obtain ⟨c,pc,prod⟩ := pn
  have rd := ad_axis w dd
  have rp := ad_axis w prod
  have ru := ad_axis w ut
  have rt := an_sum_axis w (am_closed w dd rd)
    (am_closed w prod (am_star_axis w (am_star_rev w pc))) zn
  have read := fun {x v r : X} => hs_decode_pair (x:=x) (y:=v) (a:=r) w k' l' am_refl
  constructor
  · rintro ⟨a,x,j,i,A,B,da,ap,dp,xj,uh,ie,ab⟩
    have tv := probe_dot w fr dp ap (am_star_rev w da) pc dd prod zn
    have it := aq_star w (read.mpr xj) tv
    exact ap_unique w (read.mpr ab)
      (probe_dot w fr uh ie it am_star_one ut (am_one_right w rh) out)
  intro vy
  obtain ⟨a,ra,da,_⟩ := am_star_total w rd
  obtain ⟨i,ri,ti,it,_⟩ := am_star_total w rt
  obtain ⟨x,ap⟩ := frame_sum_total w ra rp e b
  obtain ⟨j,dp⟩ := frame_sum_total w rd rp e b
  obtain ⟨A,uh⟩ := frame_sum_total w ru rh e b
  obtain ⟨B,ie⟩ := frame_sum_total w ri am_unit e b
  have tv := probe_dot w fr dp ap (am_star_rev w da) pc dd prod zn
  have val := probe_dot w fr uh ie it am_star_one ut (am_one_right w rh) out
  exact ⟨a,x,j,i,A,B,da,ap,dp,read.mp (ap_swap w tv ti),uh,ie,
    read.mp (ap_compat w val am_refl am_refl (am_rev vy))⟩

/-- With no recurrence specified, each probe has exactly one output
    row, independent of the unit frame. -/
theorem prime_probe_select (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rd : Aligned Q e d) (rp : Aligned Q e p)
    (ru : Aligned Q e u) (rh : Aligned Q e h) :
    ∃ y, Aligned Q e y ∧ ∀ b, PlaneFrame Q e o e e b →
      ∀ v, PrimeProbe Q e o K L b d p u h v ↔ SameRow Q v y := by
  obtain ⟨z,dd,_⟩ := am_total w rd d
  obtain ⟨n,c,pc,prod⟩ := scalar_norm w rp
  obtain ⟨t,rt,zn,_⟩ := ah_sum w (am_closed w dd rd)
    (am_closed w prod (am_star_axis w (am_star_rev w pc)))
  obtain ⟨r,ut,_⟩ := am_total w ru t
  obtain ⟨y,ry,out,_⟩ := ah_sum w (am_closed w ut rt) rh
  exact ⟨y,ry,fun _ fr _ => prime_probe_value w k' l' fr dd ⟨c,pc,prod⟩ zn ut rh out⟩

#print axioms PrimeProbe
#print axioms probe_dot
#print axioms prime_probe_value
#print axioms prime_probe_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
