import BXqScale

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

/-- If the column remains nonnegative through i+1, every preceding
    term is positive. The same pair attains the comparison at i. -/
theorem bxq_descent (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h))
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (fp : BUCoeff Q e o A B h p a) (ha : rc_count Q e o a)
    (two : IntrinsicSum Q e e n) (four : IntrinsicSum Q n n q)
    (aa : am_mul Q e o a a b) (qp : am_mul Q e o q p t) (gap : Smaller Q e o b t)
    (qa : am_mul Q e o q a g) (ga : am_mul Q e o g a l)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (clear : BLjClear Q e o (BUCoeff Q e o A B h) p j) :
    ∃ d c x y m, rpow_at Q e o p i d ∧ am_mul Q e o p d c ∧
      BUCoeff Q e o A B h d x ∧ BUCoeff Q e o A B h c y ∧
      rc_count Q e o x ∧ ¬ SameRow Q x o ∧ rc_count Q e o y ∧
      am_mul Q e o a x m ∧ Within Q e o y m ∧ BXqFall Q e o g l i x y := by
  have data := bu_data w law
  have hn := rc_succ (count_one w) two
  have hg := count_mul w (count_add w hn hn four) ha qa
  have hl := count_mul w hg ha ga
  refine rc_induct hi (fun i => ∀ j, IntrinsicSum Q i e j →
    BLjClear Q e o (BUCoeff Q e o A B h) p j →
    ∃ d c x y m, rpow_at Q e o p i d ∧ am_mul Q e o p d c ∧
      BUCoeff Q e o A B h d x ∧ BUCoeff Q e o A B h c y ∧
      rc_count Q e o x ∧ ¬ SameRow Q x o ∧ rc_count Q e o y ∧
      am_mul Q e o a x m ∧ Within Q e o y m ∧ BXqFall Q e o g l i x y) ?_ ?_ j ij clear
  · intro i io _ _ _
    have ie := am_one_right w (cd_axis w (rc_null io))
    exact ⟨e,p,e,a,a,(rpow_zero_iff w (cd_axis w hp.1) io).mpr am_refl,
      am_one_right w (cd_axis w hp.1),bu_start am_refl am_refl,fp,count_one w,
      am_one_live w,ha,am_one_right w (cd_axis w ha),bo_inside w,
      l,i,l,l,ga,ie,(rc_add_zero w io).mpr am_refl,am_one_right w (cd_axis w hl),bo_inside w⟩
  intro i j hi prev ij k jk pos
  have jk' : Within Q e o j k := ⟨e,count_one w,jk⟩
  obtain ⟨d,c,x,y,m,pd,dc,dx,cy,hx,nx,hy,ax,cap,fall⟩ :=
    prev j ij (fun _ _ _ pow bound => pos _ _ _ pow (within_trans w bound jk'))
  have pc := rpow_succ pd ij dc
  obtain ⟨r,hr,cr⟩ := cd_mul w hp.1 (bmo_count w hp.1 pc)
  have pr := rpow_succ pc jk cr
  obtain ⟨z,rz⟩ := data.1 r hr (bmo_live w hp.2.1 pr)
  have hz := pos k r z pr (bo_inside w) rz
  obtain ⟨u,v,px,ay,step⟩ := be_column_pair w law hp keep fp (bmo_count w hp.1 pd)
    dc cr dx cy rz
  have hu := count_mul w hp.1 hx px
  have ny : ¬ SameRow Q y o := fun yo =>
    aq_live w px hp.2.1 nx (ro_proper w (roc_nonnegative w hz) (roc_nonnegative w hu)
      ((ag_rows w am_refl am_refl ((am_zero w ay).mpr (.inr yo))).mp step)).2
  exact ⟨c,r,y,z,v,pc,cr,cy,rz,hy,ny,hz,ay,⟨u,hu,step⟩,
    bxq_advance w hg hl hi hx nx hy hz ij fall
      (fun _ _ _ _ _ => bxq_scale w ha hp.1 hx hy hz two four aa qp gap qa px ay step ax cap)⟩

#print axioms bxq_descent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
