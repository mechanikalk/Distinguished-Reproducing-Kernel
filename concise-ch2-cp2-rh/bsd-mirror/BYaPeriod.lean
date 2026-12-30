import BYaCompare
import BYaCover
import BYaUpper
import BYaBig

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

/-- Reserve one blank prime q. Select the remaining blank columns
    only after the endpoint pays the boundary of the single translation.
    The entire argument takes place in two scans with one clearing. -/
theorem bya_period (w : rw_marked Q e o f M D P)
    (src : BOData Q e o G) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (two : IntrinsicSum Q e e u) (uv : Smaller Q e o u v)
    (blank : ∀ p a, CountPrime Q e o p → ¬ CountDvd Q e o p t →
      rc_count Q e o a → IntrinsicSum Q a e p → ¬ CountDvd Q e o v a →
      ∀ y, G p y → SameRow Q y o)
    (hq : CountPrime Q e o q) (qt : ¬ CountDvd Q e o q t) (qo : G q o) :
    ∃ z j k, rc_count Q e o z ∧ ¬ SameRow Q z o ∧ BSpAvoid Q e o t z ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p z → ∀ y, G p y → SameRow Q y o) ∧
      BOScan Q e o (BSpRough Q e o z (BAOnes Q e)) o z j ∧
      am_mul Q e o u j k ∧ Within Q e o k z := by
  obtain ⟨r,hr,rq⟩ := (rc_cases hq.1).resolve_left hq.2.1
  obtain ⟨T₀,hT,prod⟩ := cd_mul w hq.1 ht
  have nT := aq_live w prod hq.2.1 nt
  have tT : CountDvd Q e o t T₀ := ⟨q,hq.1,aq_comm w prod (cd_axis w ht)⟩
  obtain ⟨d,hd,shift⟩ := bya_shift w hv nv two uv hT nT
  obtain ⟨a,ha,rd⟩ := cd_mul w hr hd
  obtain ⟨n,l,F,x,b,hn,hl,_,data,pos,rule,base,hx,nx,al,bx⟩ := bya_big w hT nT ha
  obtain ⟨s,hs,ns,clean,zeros,only⟩ := bya_cover w src hT hv nv
    (fun p i hp miss => blank p i hp (fun pt => miss (cd_trans w pt tT))) hn
  obtain ⟨y,cut⟩ := bo_exists w (bsp_rough_data w (bsp_rough_data w data hT nT) hs ns)
    (rc_null am_refl) hn
  have hy : rc_count Q e o y := by
    refine (biv_seen w cut ?_).1
    rintro i g hi ni _ (⟨_,go⟩|⟨_,⟨_,go⟩|⟨_,ig⟩⟩)
    · exact rc_null go
    · exact rc_null go
    exact pos i g hi ni ig
  obtain ⟨m,period⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hs ns) (rc_null am_refl) hs
  have hm := (bge_scan w hs ns period).1
  obtain ⟨g,_,mx⟩ := cd_mul w hm hx
  obtain ⟨h,_,sy⟩ := cd_mul w hs hy
  have gh := bya_density w hT nT hs ns hl data pos rule base cut period mx sy
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨A,yy⟩ := plus y y
  obtain ⟨B,_,dl⟩ := cd_mul w hd hl
  obtain ⟨E,xb⟩ := plus x B
  have cost : Within Q e o A E := by
    refine bya_upper w hT nT hs ns hl hd data pos rule base cut ?_ yy dl xb
    intro i j hi ni lim hj nj jd ti si
    obtain ⟨tj,bad⟩ := shift i j hi hj jd ti (only i hi ni lim ti si)
    exact ⟨tj,fun sj => bad (only j hj nj (within_trans w ⟨d,hd,jd⟩ lim) tj sj)⟩
  obtain ⟨z,hz,qs⟩ := cd_mul w hq.1 hs
  have nz := aq_live w qs hq.2.1 ns
  obtain ⟨j,next⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hz nz) (rc_null am_refl) hz
  have rm := (bop_density w hq hs ns qs period next).2
    (fun qs' => clean q hq qs' ⟨t,ht,prod⟩) r rq
  obtain ⟨k,_,uj⟩ := cd_mul w (rc_succ (count_one w) two) (count_mul w hr hm rm)
  refine ⟨z,j,k,hz,nz,(bsp_avoid_mul w hq hs qs qt).mpr
    (fun p hp ps pt => clean p hp ps (cd_trans w pt tT)),?_,next,uj,
    bya_compare w hs hm hx nx hy hr rq two rm uj qs mx sy gh yy xb cost (bhc_assoc w rd dl al) bx⟩
  intro p hp pz
  rcases count_euclid w hp hq.1 hs qs pz with pq|ps
  · exact fun y py' => src.2.2 p q y o hp.1 hp.2.1 (bhc_prime w hp hq pq) py' qo
  exact zeros p hp ps

#print axioms bya_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
