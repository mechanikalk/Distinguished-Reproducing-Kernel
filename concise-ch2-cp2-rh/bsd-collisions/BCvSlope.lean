import BCvFactor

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


/-- The two signed differences use the same slope. Only its
    representative s below p is kept as the label. -/
def BCvSlope (Q : X → X → Prop) (e o p a b x y s : X) : Prop :=
  rc_count Q e o s ∧ Smaller Q e o s p ∧ ∃ d h z,
    IntrinsicSum Q a d x ∧ IntrinsicSum Q b h y ∧
    am_mul Q e o d z h ∧ BVAt Q e o p z s

theorem bcv_slope (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (ap : Smaller Q e o a p) (xp : Smaller Q e o x p) (ne : ¬ SameRow Q a x) :
    ∃ s, BCvSlope Q e o p a b x y s := by
  have grp := an_group w
  obtain ⟨d,ad⟩ := grp.reversible.onto a x
  obtain ⟨h,bh⟩ := grp.reversible.onto b y
  have hd := bpo_diff w (.inl hx) (.inl ha) (an_swap w ad)
  have hh := bpo_diff w (.inl hy) (.inl hb) (an_swap w bh)
  have rd := am_star_axis w (whole_real w hd)
  have nd := fun do' => ne ((rc_add_zero w do').mp ad)
  have pd : ¬ BVNull Q e o p d :=
    fun hit => ne (bv_unique w hp ha hx ap xp ⟨d,ad,hit⟩ (bv_equal w hp am_refl))
  obtain ⟨z,zd⟩ := ap_divide w rd (am_star_axis w (whole_real w hh)) nd
  have dz := aq_comm w zd rd
  obtain ⟨D₁,dd,_⟩ := am_total w rd d
  obtain ⟨H₁,dh,_⟩ := am_total w rd h
  have hD := whole_square w hd dd
  have miss : ¬ CountDvd Q e o p D₁ := by
    intro hit
    have null := (bcv_null w hp (.inl hD)).mpr (bhc_signed hit)
    exact ((bcv_null_factors w hp hd hd dd null).elim pd pd)
  obtain ⟨s,hs,sp,zs⟩ := bv_reduce w hp hD miss (whole_mul w hd hh dh) (am_compose w dd dz dh)
  exact ⟨s,hs,sp,d,h,z,ad,bh,dz,zs⟩

theorem bcv_slope_unique (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ne : ¬ SameRow Q a x) (left : BCvSlope Q e o p a b x y s)
    (right : BCvSlope Q e o p a b u v t) (xu : SameRow Q x u)
    (yv : SameRow Q y v) : SameRow Q s t := by
  obtain ⟨hs,sp,d,h,z,ad,bh,dz,zs⟩ := left
  obtain ⟨ht,tp,r,l,q,ar,bl,rq,qt⟩ := right
  have grp := an_group w
  have nd := fun do' => ne ((rc_add_zero w do').mp ad)
  have dr := grp.cancel ad ar xu
  have hl := grp.cancel bh bl yv
  have zq := (am_cancel w nd dz (am_move w rq (am_rev dr) am_refl am_refl)).mpr hl
  exact bv_unique w hp hs ht sp tp (bv_at_move w zs zq am_refl) qt

theorem bcv_slope_move (w : rw_marked Q e o f M D P)
    (old : BCvSlope Q e o p a b x y s) (st : SameRow Q s t) :
    BCvSlope Q e o p a b x y t := by
  obtain ⟨hs,⟨l,hl,nl,sl⟩,d,h,z,ad,bh,dz,zs⟩ := old
  exact ⟨count_move w hs st,⟨l,hl,nl,(ag_rows w st am_refl am_refl).mp sl⟩,
    d,h,z,ad,bh,dz,bv_at_move w zs am_refl st⟩

/-- Every hit with this label reduces to the very same line
    through the chosen hit. -/
theorem bcv_slope_line (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ha : rc_count Q e o a) (hx : rc_count Q e o x)
    (ray : BCvSlope Q e o p a b x y s) (sa : am_mul Q e o s a k)
    (kt : IntrinsicSum Q k t b) (sx : am_mul Q e o s x r)
    (rt : IntrinsicSum Q r t q) : BVAt Q e o p y q := by
  obtain ⟨hs,_,d,h,z,ad,bh,dz,zs⟩ := ray
  have hd := bpo_diff w (.inl hx) (.inl ha) (an_swap w ad)
  obtain ⟨u,sd,_⟩ := am_total w (cd_axis w hs) d
  have hu := bv_mul w hp hd (.inl hs) (bv_equal w hp am_refl) zs dz
    (aq_comm w sd (am_star_axis w (whole_real w hd)))
  exact bv_add w hp (bv_equal w hp am_refl) hu bh (bp_swap w (ag_distrib w ad sa sd sx) rt kt)

#print axioms BCvSlope
#print axioms bcv_slope
#print axioms bcv_slope_unique
#print axioms bcv_slope_move
#print axioms bcv_slope_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
