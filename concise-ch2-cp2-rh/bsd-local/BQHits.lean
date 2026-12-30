import BQCell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b m n s x y z : X} {H : X → Prop}

/-- A row below the new endpoint was already in the previous range. -/
theorem bqh_back (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a e b) (xb : Within Q e o x b)
    (ne : ¬ SameRow Q x b) : Within Q e o x a := by
  obtain ⟨d,hd,xd⟩ := xb
  obtain ⟨u,hu,ud⟩ := (rc_cases hd).resolve_left (fun h => ne ((rc_add_zero w h).mp xd))
  obtain ⟨_,xu⟩ := (an_group w).reversible.toProbeSum.total x u
  have eq := rc_injective w (defect_assoc w xu ud xd) ab am_refl
  exact ⟨u,hu,(ag_rows w am_refl am_refl eq).mp xu⟩

/-- A hit can account for only one of the three distinct rows.
    A miss leaves all the witnesses in the preceding range. -/
theorem bq_hits (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e n)
    (move : ∀ u v, H u → SameRow Q u v → H v)
    (read : CountRead Q e o H m a s)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xm : Within Q e o x m) (tx : H x)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (ym : Within Q e o y m) (ty : H y)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o) (zm : Within Q e o z m) (tz : H z)
    (xy : ¬ SameRow Q x y) (xz : ¬ SameRow Q x z) (yz : ¬ SameRow Q y z) :
    ¬ SameRow Q a n := by
  let seen : X → X → Prop := fun t u =>
    rc_count Q e o u ∧ ¬ SameRow Q u o ∧ Within Q e o u t ∧ H u
  let bounds : X → X → X → Prop := fun t j _ =>
    rc_count Q e o j ∧
    (∀ u, seen t u → ¬ SameRow Q j o) ∧
    (∀ u v, seen t u → seen t v → ¬ SameRow Q u v → ¬ SameRow Q j e) ∧
    (∀ u v r, seen t u → seen t v → seen t r → ¬ SameRow Q u v →
      ¬ SameRow Q u r → ¬ SameRow Q v r → ¬ SameRow Q j n)
  refine (read bounds ?_ ?_).2.2.2 x y z ⟨hx,nx,xm,tx⟩ ⟨hy,ny,ym,ty⟩ ⟨hz,nz,zm,tz⟩ xy xz yz
  · intro t j l to' jo _
    have empty : ∀ u, seen t u → False := by
      rintro u ⟨hu,nu,⟨_,hd,ud⟩,_⟩
      exact nu (ro_proper w (roc_nonnegative w hu) (roc_nonnegative w hd)
        ((ag_rows w am_refl am_refl to').mp ud)).1
    exact ⟨rc_null jo,fun u hu => (empty u hu).elim,fun u _ hu => (empty u hu).elim,
      fun u _ _ hu => (empty u hu).elim⟩
  rintro p t j l k h _ ⟨hj,one,pair,three⟩ pt step
  have back : ∀ u, seen t u → ¬ SameRow Q u t → seen p u :=
    fun _ hu ne => ⟨hu.1,hu.2.1,bqh_back w pt hu.2.2.1 ne,hu.2.2.2⟩
  rcases step with ⟨_,jk,_⟩|⟨miss,jk,_⟩
  · refine ⟨rc_succ hj jk,fun _ _ => roc_live w hj jk,?_,?_⟩
    · intro u v hu hv uv ke
      have jo := rc_injective w jk ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 ke
      rcases hs_row_cases w u t with ut|ut
      · exact one v (back v hv (fun vt => uv (am_trans ut (am_rev vt)))) jo
      exact one u (back u hu ut) jo
    intro u v r hu hv hr uv ur vr kn
    have je := rc_injective w jk two kn
    rcases hs_row_cases w u t with ut|ut
    · exact pair v r (back v hv (fun vt => uv (am_trans ut (am_rev vt))))
        (back r hr (fun rt => ur (am_trans ut (am_rev rt)))) vr je
    rcases hs_row_cases w v t with vt|vt
    · exact pair u r (back u hu ut) (back r hr (fun rt => vr (am_trans vt (am_rev rt)))) ur je
    exact pair u v (back u hu ut) (back v hv vt) uv je
  have earlier : ∀ u, seen t u → seen p u :=
    fun u hu => back u hu (fun ut => miss (move u t hu.2.2.2 ut))
  exact ⟨count_move w hj jk,
    fun u hu ko => one u (earlier u hu) (am_trans jk ko),
    fun u v hu hv uv ke => pair u v (earlier u hu) (earlier v hv) uv (am_trans jk ke),
    fun u v r hu hv hr uv ur vr kn =>
      three u v r (earlier u hu) (earlier v hv) (earlier r hr) uv ur vr (am_trans jk kn)⟩

#print axioms bqh_back
#print axioms bq_hits
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
