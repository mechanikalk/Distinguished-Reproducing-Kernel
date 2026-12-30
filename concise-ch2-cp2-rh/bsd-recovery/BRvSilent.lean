import BMoReturn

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- If the first r totals vanish, spacing a cannot contribute
    unless a r ≤ n. Check both interpolation endpoints. -/
theorem brv_silent (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hr : rc_count Q e o r) (hn : rc_count Q e o n)
    (blank : ∀ i y, rc_count Q e o i → Within Q e o i r → BOTotal Q e o F i y → SameRow Q y o)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (ra : am_mul Q e o r a t) (miss : Smaller Q e o n t)
    (read : BKAt Q e o F n a v) : SameRow Q v o := by
  obtain ⟨i,q,d,s,t',A,B,x,y,_,hi,iq,⟨hq,hd,_,z,aq,zd⟩,_,_,_,old,cur,_,_,_,sA,tB,xy⟩ :=
    bk_interpolate w data ha na hn read
  have qr : Within Q e o q r := by
    rcases bds_bound w (.inl hq) hr with gt|le
    · obtain ⟨u,hu,_,ru⟩ := gt
      have tz := be_mono w ha ⟨u,hu,ru⟩ (aq_comm w ra (cd_axis w ha)) aq
      exact (read_no_back w miss (within_trans w tz ⟨d,hd,zd⟩)).elim
    exact le
  have le : Within Q e o i q := by
    rcases iq with ⟨io,qo⟩|ie
    · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans io (am_rev qo))⟩
    exact ⟨e,count_one w,ie⟩
  have xo := (am_zero w sA).mpr (.inr (blank i A hi (within_trans w le qr) old))
  have yo := (am_zero w tB).mpr (.inr (blank q B hq qr cur))
  exact am_trans (am_rev ((rc_add_zero w yo).mp xy)) xo

theorem brv_unit (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    rpow_at Q e o e k e := by
  refine rc_induct hk (fun i => rpow_at Q e o e i e) ?_ ?_
  · exact fun _ io => rpow_null (cd_axis w (count_one w)) io am_refl
  exact fun _ _ _ ih step => rpow_succ ih step am_one_left

#print axioms brv_silent
#print axioms brv_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
