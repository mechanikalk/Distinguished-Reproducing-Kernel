import BOrFactor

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

/-- The successor of l v has a prime divisor missing l. -/
theorem bor_prime (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (lv : am_mul Q e o l v a) (ae : IntrinsicSum Q a e r) :
    ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p l ∧ CountDvd Q e o p r := by
  have ha := count_mul w hl hv lv
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have ne : ¬ SameRow Q r e := fun re => aq_live w lv nl nv (rc_injective w ae oe re)
  obtain ⟨p,hp,pr⟩ := count_prime_factor w (rc_succ ha ae) (roc_live w ha ae) ne
  refine ⟨p,hp,?_,pr⟩
  intro pl
  have pa := cd_trans w pl (show CountDvd Q e o l a from ⟨v,hv,lv⟩)
  exact bp_odd_one w hp (bhc_signed (cd_diff w hp.1 (count_one w) pa pr ae))

/-- For any ordinate c put g = B − c² and x = l g. The signed difference
    on the original cubic is g (l v + 1). Choose the prime from the second
    factor. It misses l even when g is blank. -/
theorem bor_offset (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hc : rc_count Q e o c) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (late : ∀ y, Within Q e o l y → ∃ v, rc_count Q e o v ∧ ¬ SameRow Q v o ∧
      IntrinsicSum Q y A v) :
    ∃ p x z, CountPrime Q e o p ∧ ¬ CountDvd Q e o p l ∧ Whole Q e o x ∧
      BUError Q e o A B x c z ∧ BVNull Q e o p z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨b,hb,cc⟩ := cd_mul w hc hc
  obtain ⟨g,bg⟩ := grp.reversible.onto b B
  have hg := bpo_diff w hB (.inl hb) (an_swap w bg)
  have rg := am_star_axis w (whole_real w hg)
  obtain ⟨x,lg,_⟩ := am_total w (cd_axis w hl) g
  obtain ⟨r,s,j,v,cube,Ax,rs,hv,nv,xv⟩ := bor_factor w hA hl hg lg late
  obtain ⟨a,ha,lv⟩ := cd_mul w hl hv
  obtain ⟨R,ae⟩ := plus a e
  obtain ⟨p,hp,pl,pr⟩ := bor_prime w hl nl hv nv lv ae
  obtain ⟨z,gR,_⟩ := am_total w rg R
  have ga := bhc_assoc w (aq_comm w lg rg) lv xv
  have jg := ag_distrib w ae ga (am_one_right w rg) gR
  obtain ⟨u,ju⟩ := plus j B
  have bz := an_swap w (defect_assoc w jg (an_swap w bg) ju)
  have zero := (bcv_null w hp (.inl (rc_succ ha ae))).mpr (bhc_signed pr)
  exact ⟨p,x,z,hp,pl,whole_mul w (.inl hl) hg lg,⟨r,s,j,u,b,cube,Ax,rs,ju,cc,bz⟩,
    bv_null_scale w hg zero gR⟩

#print axioms bor_prime
#print axioms bor_offset
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
