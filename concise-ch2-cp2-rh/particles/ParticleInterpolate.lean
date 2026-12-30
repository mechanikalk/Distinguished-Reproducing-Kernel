import ParticleRay

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d i n p r s t y z A B C D : X}

/-- At opposite arguments the sum of the two readings doubles the
    constant term. Once it is recovered, a single cancellation recovers
    the linear term. Only the argument has to be a nonzero scalar. -/
theorem particle_opposites (w : rw_marked Q e o f M D₀ P)
    (st : IntrinsicSum Q s t o) (ns : ¬ SameRow Q s o)
    (first : ∃ z u v, am_mul Q e o s b u ∧ am_mul Q e o s B v ∧
      IntrinsicSum Q a u z ∧ IntrinsicSum Q A v z)
    (second : ∃ y x l, am_mul Q e o t b x ∧ am_mul Q e o t B l ∧
      IntrinsicSum Q a x y ∧ IntrinsicSum Q A l y) :
    SameRow Q a A ∧ SameRow Q b B := by
  obtain ⟨z,u,v,sb,sB,au,Av⟩ := first
  obtain ⟨y,x,l,tb,tB,ax,Al⟩ := second
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨j,aa⟩ := plus a a
  obtain ⟨k,AA⟩ := plus A A
  have left := raq_medial w aa (ad_right w g st sb tb am_zero_left) au ax (zero j).2
  have right := raq_medial w AA (ad_right w g st sB tB am_zero_left) Av Al (zero k).2
  have aA := ri_half_unique w aa AA (g.single left right)
  exact ⟨aA,(am_cancel w ns sb sB).mpr
    (g.cancel ((ag_rows w aA am_refl am_refl).mp au) Av am_refl)⟩

/-- Opposite arguments have the same square. Both readings therefore
    use the same two parity sums, even if all their witnesses differ. -/
theorem particle_ray_factor (w : rw_marked Q e o f M D₀ P)
    (st : IntrinsicSum Q s t o) (ss : am_mul Q e o s s r)
    (first : RayValue Q e o s a b c d z) (second : RayValue Q e o t a b c d y) :
    ∃ u v g h k l, am_mul Q e o r c u ∧ am_mul Q e o r d v ∧
      IntrinsicSum Q a u g ∧ IntrinsicSum Q b v h ∧
      am_mul Q e o s h k ∧ am_mul Q e o t h l ∧
      IntrinsicSum Q g k z ∧ IntrinsicSum Q g l y := by
  obtain ⟨j,u,v,g,h,k,sj,jc,jd,au,bv,sh,gk⟩ := first
  obtain ⟨m,U,V,G,H,l,tm,mc,md,aU,bV,tH,Gl⟩ := second
  have group := an_group w
  have jr := am_congr w sj ss am_refl am_refl
  have rc := am_move w jc jr am_refl am_refl
  have rd := am_move w jd jr am_refl am_refl
  obtain ⟨x,sx,_⟩ := am_total w (ad_axis w ss) t
  have rx := ag_distrib w st ss sx (am_zero_right w (ad_axis w ss))
  have xm := ad_right w group st sx tm am_zero_left
  have mr := an_unique w xm (an_swap w rx)
  have Uu := am_congr w mc rc mr am_refl
  have Vv := am_congr w md rd mr am_refl
  have Gg := group.single ((ag_rows w am_refl Uu am_refl).mp aU) au
  have Hh := group.single ((ag_rows w am_refl Vv am_refl).mp bV) bv
  exact ⟨u,v,g,h,k,l,rc,rd,au,bv,sh,am_move w tH am_refl Hh am_refl,gk,
    (ag_rows w Gg am_refl am_refl).mp Gl⟩

/-- Agreement on an opposite pair gives separate agreement on the
    even and odd polynomials evaluated at the common square. -/
theorem particle_parity (w : rw_marked Q e o f M D₀ P)
    (st : IntrinsicSum Q s t o) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s r)
    (first : ∃ z, RayValue Q e o s a b c d z ∧ RayValue Q e o s A B C D z)
    (second : ∃ z, RayValue Q e o t a b c d z ∧ RayValue Q e o t A B C D z) :
    (∃ g u U, am_mul Q e o r c u ∧ am_mul Q e o r C U ∧
      IntrinsicSum Q a u g ∧ IntrinsicSum Q A U g) ∧
    (∃ h v V, am_mul Q e o r d v ∧ am_mul Q e o r D V ∧
      IntrinsicSum Q b v h ∧ IntrinsicSum Q B V h) := by
  obtain ⟨z,sz,sZ⟩ := first
  obtain ⟨y,ty,tY⟩ := second
  obtain ⟨u,v,g,h,k,l,rc,rd,au,bv,sh,th,gk,gl⟩ := particle_ray_factor w st ss sz ty
  obtain ⟨U,V,G,H,K,L,rC,rD,AU,BV,sH,tH,GK,GL⟩ := particle_ray_factor w st ss sZ tY
  obtain ⟨gG,hH⟩ := particle_opposites (a:=g) (A:=G) (b:=h) (B:=H) w st ns
    ⟨z,k,K,sh,sH,gk,GK⟩ ⟨y,l,L,th,tH,gl,GL⟩
  exact ⟨⟨G,u,U,rc,rC,(ag_rows w am_refl am_refl gG).mp au,AU⟩,
    ⟨H,v,V,rd,rD,(ag_rows w am_refl am_refl hH).mp bv,BV⟩⟩

/-- The four readings at the unit, its opposite, a quarter turn and
    its opposite determine all four coefficient rows. -/
theorem particle_interpolate (w : rw_marked Q e o f M D₀ P)
    (hi : Turn Q e o i) (en : IntrinsicSum Q e n o) (ip : IntrinsicSum Q i p o)
    (one : ∃ z, RayValue Q e o e a b c d z ∧ RayValue Q e o e A B C D z)
    (minus : ∃ z, RayValue Q e o n a b c d z ∧ RayValue Q e o n A B C D z)
    (turn : ∃ z, RayValue Q e o i a b c d z ∧ RayValue Q e o i A B C D z)
    (back : ∃ z, RayValue Q e o p a b c d z ∧ RayValue Q e o p A B C D z) :
    SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D := by
  obtain ⟨m,em,im⟩ := hi
  have ii := am_move w im am_refl am_refl (an_unique w em en)
  have ni : ¬ SameRow Q i o := fun io =>
    am_one_live w ((am_zero w (an_square_inverse w en ii ip)).mpr (.inl io))
  obtain ⟨ac,bd⟩ := particle_parity w en (am_one_live w) am_one_left one minus
  obtain ⟨AC,BD⟩ := particle_parity w ip ni ii turn back
  obtain ⟨aA,cC⟩ := particle_opposites w en (am_one_live w) ac AC
  obtain ⟨bB,dD⟩ := particle_opposites w en (am_one_live w) bd BD
  exact ⟨aA,bB,cC,dD⟩

#print axioms particle_opposites
#print axioms particle_ray_factor
#print axioms particle_parity
#print axioms particle_interpolate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
