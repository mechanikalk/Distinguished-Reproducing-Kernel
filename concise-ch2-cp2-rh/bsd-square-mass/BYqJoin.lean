import BYqStride
import BYqLocal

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Only the original entries below n are used. The same constant l must
    work at each of the two cutoffs used for a prime block. -/
def BYqMass (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (q l m n : X) : Prop :=
  ∃ H u v a, BYqPart Q e o F (BYqImage Q e o q m) H ∧
    BOScan Q e o H o n u ∧ am_mul Q e o u u v ∧ am_mul Q e o l v a ∧ Within Q e o n a

/-- If g=d² and d is a nontrivial p-power, use g/p times the longer
    scan and g times the shorter scan. Both land at exactly g·n. -/
theorem byq_join (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hq : rc_count Q e o q) (hl : rc_count Q e o l)
    (block : BXBlock Q e o p k d m a)
    (keep : ¬ CountDvd Q e o p h) (pq : ¬ CountDvd Q e o p q)
    (dd : am_mul Q e o d d g) (hn : rc_count Q e o n)
    (pn : am_mul Q e o p n t) (gn : am_mul Q e o g n N)
    (first : BYqMass Q e o (BUCoeff Q e o A B h) q l m t)
    (second : BYqMass Q e o (BUCoeff Q e o A B h) q l m n) :
    BYqMass Q e o (BUCoeff Q e o A B h) q l a N := by
  obtain ⟨hp,nk,pow,hm,pm,dm⟩ := block
  have law := bu_law w hA hB hh
  have data := bu_data w law
  have sizes := bmag_size_data w data
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,two⟩ := plus e e
  have hb := rc_succ (count_one w) two
  obtain ⟨r,_,four⟩ := cd_mul w hb hb
  obtain ⟨j,kk⟩ := plus k k
  have pg := rpow_add w pow pow kk dd
  have nj := aq_live w ((ri_double w two).mpr kk) (ri_two_live w two) nk
  obtain ⟨i,c,col,_,pc⟩ := (rpow_cases pg).resolve_left (fun bad => nj bad.1)
  have hc := bmo_count w hp.1 col
  have nc := bmo_live w hp.2.1 col
  have hg := bmo_count w hp.1 pg
  obtain ⟨x,cx⟩ := sizes.1 c hc nc
  obtain ⟨y,gy⟩ := sizes.1 g hg (bmo_live w hp.2.1 pg)
  have ct := bhc_assoc w (aq_comm w pc (cd_axis w hc)) pn gn
  obtain ⟨H,u,_,_,ph,hu,uu,lu,big⟩ := first
  obtain ⟨I,v,_,_,pi',iv,vv,lv,small⟩ := second
  have fac := bsp_factor_base w law
  obtain ⟨R,α,left,lr,xu⟩ := byq_stride w data fac hq hm hp pq pm pow nk dd dm
    col (.inr pc) cx ph (count_mul w hp.1 hn pn) ct hu
  obtain ⟨S,β,right,rs,yv⟩ := byq_stride w data fac hq hm hp pq pm pow nk dd dm
    pg (.inl am_refl) gy pi' hn gn iv
  have joint : BYqPart Q e o (BUCoeff Q e o A B h) (BYqImage Q e o q a) (BWySum Q R S) := by
    refine byq_add w left right ?_ (fun _ hit => hit.elim (fun l => l.1) (fun r => r.1))
    rintro _ ⟨_,_,_,miss,ci⟩ ⟨_,_,hj,_,gj⟩
    exact byq_separate w hp hc nc pc ci miss hj gj
  obtain ⟨z,scan⟩ := bo_exists w joint.1 (rc_null am_refl) (count_mul w hg hn gn)
  have hz := byq_count w joint scan
  obtain ⟨s,hs,zz⟩ := cd_mul w hz hz
  obtain ⟨a₁,_,ls⟩ := cd_mul w hl hs
  exact ⟨_,z,s,a₁,joint,scan,zz,ls,byq_local w hA hB hh hp keep col pc hl hn
    (byq_count w ph hu) (byq_count w pi' iv) two four uu vv lu lv pn big small cx gy xu yv
    (bwy_scan w left.1 right.1 lr rs scan) zz ls gn⟩

#print axioms BYqMass
#print axioms byq_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
