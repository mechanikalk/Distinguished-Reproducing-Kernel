import OPCorrectionScale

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

/-- A whole nontrivial prime power removed from x. Its base
    misses the complementary factor m. -/
def OPFullBlock (Q : X → X → Prop) (e o x m q j b : X) : Prop :=
  CountPrime Q e o q ∧ (¬ SameRow Q j o) ∧ rc_count Q e o m ∧
  (¬ CountDvd Q e o q m) ∧ ∃ y h, rpow_at Q e o q j y ∧
    DivisorRead Q e o y h b ∧ am_mul Q e o y m x

/-- Scan the full powers in any order. Start at (1,0).
    Only a sum equal to r changes the product of lengths and
    the numerator of the accumulated weight. -/
def OPWeightScan (Q : X → X → Prop) (e o r x d u : X) : Prop :=
  ∀ T : X → X → X → Prop,
    (∀ z, SameRow Q z e → T z e o) →
    (∀ z m q j b g v, OPFullBlock Q e o z m q j b → (¬ SameRow Q b r) →
      T m g v → T z g v) →
    (∀ z m q j b g v l h a i n p s,
      OPFullBlock Q e o z m q j b → SameRow Q b r → T m g v →
      rc_count Q e o l → IntrinsicSum Q l e q → IntrinsicSum Q j e h →
      am_mul Q e o j l a → am_mul Q e o h g i → am_mul Q e o a g n →
      am_mul Q e o h v p → IntrinsicSum Q n p s → T z i s) →
    T x d u

/-- Construct a scan by peeling off complete powers. No
    condition on the sum of the endpoint is used here. -/
theorem op_weight_scan (w : rw_marked Q e o f M D P)
    (read : DivisorRead Q e o x c s) (r : X) :
    ∃ d u, rc_count Q e o d ∧ rc_count Q e o u ∧ OPWeightScan Q e o r x d u := by
  refine row_count_descent w (fun z => ∀ a b, DivisorRead Q e o z a b →
    ∃ g v, rc_count Q e o g ∧ rc_count Q e o v ∧ OPWeightScan Q e o r z g v)
    ?_ (count_read_counts w read.2).1 c s read
  intro z hz ih a b whole
  rcases hs_row_cases w z e with ze|ne
  · exact ⟨e,o,count_one w,rc_null am_refl,fun _ seed _ _ => seed z ze⟩
  obtain ⟨q,hq,qz⟩ := count_prime_factor w hz whole.1 ne
  obtain ⟨j,y,m,h,t,i,p,tj,full,ym,free,power,base,_⟩ := op_split_read w hq whole
  have hm := (count_read_counts w base.2).1
  have hy := (count_read_counts w power.2).1
  have ye : ¬ SameRow Q y e := fun eq =>
    free (cd_move w qz am_refl (am_congr w ym am_one_left eq am_refl))
  have drop := cd_drop w hm hy whole.1 (aq_comm w ym (cd_axis w hm)) ye
  obtain ⟨g,v,hg,hv,rest⟩ := ih m hm drop i p base
  have block : OPFullBlock Q e o z m q j t :=
    ⟨hq,(multiplicity_support w hq tj).mp qz,hm,free,y,h,full,power,ym⟩
  rcases hs_row_cases w t r with tr|miss
  · have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨l,hl,le⟩ := (rc_cases hq.1).resolve_left hq.2.1
    obtain ⟨k,je⟩ := plus j e
    have hj := rpow_count full
    have hk := rc_succ hj je
    obtain ⟨a',ha',jl⟩ := cd_mul w hj hl
    obtain ⟨d,hd,kg⟩ := cd_mul w hk hg
    obtain ⟨n,hn,ag⟩ := cd_mul w ha' hg
    obtain ⟨p',hp',kv⟩ := cd_mul w hk hv
    obtain ⟨u,np⟩ := plus n p'
    exact ⟨d,u,hd,count_add w hn hp' np,fun T seed skip step =>
      step z m q j t g v l k a' d n p' u block tr (rest T seed skip step) hl le je jl kg ag kv np⟩
  exact ⟨g,v,hg,hv,fun T seed skip step => skip z m q j t g v block miss (rest T seed skip step)⟩

#print axioms OPFullBlock
#print axioms OPWeightScan
#print axioms op_weight_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
