import AbcBucketWidth
import AbcCeilingMass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {A T F N I J E : X}

/-- The length l is chosen after q and F. At this length the overhead
    is exactly 5l, so the five added units in m pay for every extra place. -/
theorem abc_bucket_length (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e A) (three : IntrinsicSum Q A e T)
    (five : IntrinsicSum Q T A J) (hq : rc_count Q e o q) (hF : rc_count Q e o F) :
    ∃ l E, rc_count Q e o l ∧ (¬ SameRow Q l o) ∧ rc_count Q e o E ∧
      am_mul Q e o J l E ∧ AbcBucketOverhead Q e l q F E := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨c,qq⟩ := plus q q
  obtain ⟨d,cF⟩ := plus c F
  obtain ⟨i,de⟩ := plus d e
  obtain ⟨j,ie⟩ := plus i e
  obtain ⟨l,je⟩ := plus j e
  have hj := rc_succ (rc_succ (count_add w (count_add w hq hq qq) hF cF) de) ie
  have hl := rc_succ hj je
  have hA := rc_succ (count_one w) two
  have hT := rc_succ hA three
  obtain ⟨E,hE,Jl⟩ := cd_mul w (count_add w hT hA five) hl
  obtain ⟨a,ll⟩ := plus l l
  obtain ⟨b,aa⟩ := plus a a
  obtain ⟨g,_,Tl⟩ := cd_mul w hT hl
  have Al := (ri_double w two).mpr ll
  have al := ad_right w law three Al am_one_left Tl
  have ga := ad_right w law five Tl Al Jl
  exact ⟨l,E,hl,roc_live w hj je,hE,Jl,a,b,c,d,i,j,l,ll,aa,qq,cF,de,ie,je,
    az_rotate w (an_swap w al) aa ga⟩

/-- For positive t, a width of three times t contains both the final
    tag and the extra place needed between successive power ceilings. -/
theorem abc_bucket_places (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (tt : IntrinsicSum Q t t r) (rt : IntrinsicSum Q r t h) :
    ∃ i j, rc_count Q e o i ∧ rc_count Q e o j ∧ IntrinsicSum Q i e j ∧ IntrinsicSum Q j e h := by
  obtain ⟨p,hp,pe⟩ := (rc_cases ht).resolve_left nt
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,tp⟩ := plus t p
  obtain ⟨i,ap⟩ := plus a p
  obtain ⟨j,at'⟩ := plus a t
  have ha := count_add w ht hp tp
  have ae := (rc_add_step w pe tp).mp tt
  have te := az_rotate w (an_swap w ae) at' rt
  exact ⟨i,j,count_add w ha hp ap,count_add w ha ht at', (rc_add_step w pe ap).mp at',an_swap w te⟩

/-- Scaling both exponents by the same count preserves the label test. -/
theorem abc_bucket_scale (w : rw_marked Q e o f M D P) {Y : X}
    (hY : rc_count Q e o Y) (hg : rc_count Q e o g)
    (mg : am_mul Q e o m g h) (vg : am_mul Q e o v g s)
    (hit : AbcCeilingLight Q e o m v k Y a b j) : AbcCeilingLight Q e o h s k Y a b j := by
  obtain ⟨mass,x,y,jm,yv,xy⟩ := hit
  have hx := abc_power_count w mass.1 jm
  have hy := abc_power_count w hY yv
  obtain ⟨p,_,xp,_⟩ := rpow_total w (cd_axis w hx) hg
  obtain ⟨q,_,yq,_⟩ := rpow_total w (cd_axis w hy) hg
  exact ⟨mass,p,q,abc_power_iterate w jm xp mg,abc_power_iterate w yv yq vg,
    abc_power_mono w hx hy xy xp yq⟩

#print axioms abc_bucket_length
#print axioms abc_bucket_places
#print axioms abc_bucket_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
