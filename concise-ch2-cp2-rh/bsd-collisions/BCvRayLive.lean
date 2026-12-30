import BCvRay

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


/-- For u = 1 + s (s+1) and l = 2s+1 the identity 4u = l² + 3
    excludes a common zero away from the prime three. -/
theorem bcv_ray_live (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e a) (three : IntrinsicSum Q a e b)
    (good : ¬ CountDvd Q e o p b)
    (hs : rc_count Q e o s) (se : IntrinsicSum Q s e i)
    (si : IntrinsicSum Q s i l) (prod : am_mul Q e o s i m)
    (me : IntrinsicSum Q m e u) (nu : BVNull Q e o p u)
    (nl : BVNull Q e o p l) : False := by
  have ha := rc_succ (count_one w) two
  have hb := rc_succ ha three
  have hi := rc_succ hs se
  have hl := count_add w hs hi si
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,ss⟩ := plus s s
  obtain ⟨g,ii⟩ := plus i i
  obtain ⟨j,hj,aa⟩ := cd_mul w ha ha
  obtain ⟨k,_,fm⟩ := cd_mul w hj (count_mul w hs hi prod)
  obtain ⟨r,_,ll⟩ := cd_mul w hl hl
  obtain ⟨z,_,fu⟩ := cd_mul w hj (rc_succ (count_mul w hs hi prod) me)
  have dg := aq_quad w aa prod ((ri_double w two).mpr ss) ((ri_double w two).mpr ii) fm
  have eg := az_rotate w (an_swap w se) si ii
  have ed := az_rotate w (an_swap w se) ss (an_swap w si)
  have ek := bp_square_gap w am_one_left ll eg ed dg
  have eb := az_rotate w two (an_swap w three) ((ri_double w two).mp aa)
  have kj := ag_distrib w me fm (am_one_right w (cd_axis w hj)) fu
  have rz := defect_assoc w (an_swap w ek) eb kj
  have nb := bv_null_diff w hp (bv_null_mul w hp nl nl ll) (bv_null_scale w (.inl hj) nu fu) rz
  exact good (bp_even_count w hp hb ((bcv_null w hp (.inl hb)).mp nb))

/-- The three coefficients on a line of intercept t cannot all
    vanish. If the leading and middle ones vanish then t vanishes,
    leaving the original constant A. -/
theorem bcv_ray_nonzero (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (na : ¬ BVNull Q e o p A) (two : IntrinsicSum Q e e a)
    (three : IntrinsicSum Q a e b) (good : ¬ CountDvd Q e o p b)
    (hs : rc_count Q e o s) (ht : Whole Q e o t)
    (se : IntrinsicSum Q s e i) (si : IntrinsicSum Q s i l)
    (prod : am_mul Q e o s i m) (me : IntrinsicSum Q m e u)
    (lt : am_mul Q e o l t v) (tt : am_mul Q e o t t k) (ka : IntrinsicSum Q k A n)
    (all : BVNull Q e o p u ∧ BVNull Q e o p v ∧ BVNull Q e o p n) : False := by
  have hl := count_add w hs (rc_succ hs se) si
  have nt := (bcv_null_factors w hp (.inl hl) ht lt all.2.1).resolve_left
    (bcv_ray_live w hp two three good hs se si prod me all.1)
  exact na (bv_null_diff w hp (bv_null_mul w hp nt nt tt) all.2.2 ka)

#print axioms bcv_ray_live
#print axioms bcv_ray_nonzero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
