import OPColumnSplit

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

/-- One immediate factor and any nonunit cofactor of an odd norm
    produce another representation with both coordinates above one.
    Neither input is assumed to have distinct generators. -/
theorem op_column_second (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (odd : ¬ CountDvd Q e o d n) (hp : rc_count Q e o p) (pe : ¬ SameRow Q p e)
    (cover : CountCover Q e o p) (hq : rc_count Q e o q) (qe : ¬ SameRow Q q e)
    (pq : am_mul Q e o p q n) (first : SignedSquares Q e o p) (second : SignedSquares Q e o q) :
    ∃ u v r s, rc_count Q e o u ∧ Smaller Q e o e u ∧ rc_count Q e o v ∧ Smaller Q e o e v ∧
      am_mul Q e o u u r ∧ am_mul Q e o v v s ∧ IntrinsicSum Q r s n := by
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp ⟨q,hq,pq⟩)
  have oq : ¬ CountDvd Q e o d q := fun dq => odd (cd_trans w dq ⟨p,hp,aq_comm w pq (cd_axis w hq)⟩)
  obtain ⟨a,b,x,y,ha,hb,ba,_,aa,bb,xy,live⟩ := op_ordered_legs w two first op' pe
  obtain ⟨c,f',g,h,hc,hf,fc,ec,cc,ff,gh,_⟩ := op_ordered_legs w two second oq qe
  obtain ⟨j,_,ac⟩ := cd_mul w ha hc
  obtain ⟨k,_,bf⟩ := cd_mul w hb hf
  obtain ⟨l,_,af⟩ := cd_mul w ha hf
  obtain ⟨m,_,bc⟩ := cd_mul w hb hc
  obtain ⟨u,v,hu,hv,ku,lm,eu,ev⟩ := op_cross_bounds w ha hb hc hf ba (live cover) fc ec ac bf af bc
  obtain ⟨r,_,uu⟩ := cd_mul w hu hu
  obtain ⟨s,_,vv⟩ := cd_mul w hv hv
  exact ⟨u,v,r,s,hu,eu,hv,ev,uu,vv,op_compose_legs w ha hb hc hf
    aa bb xy cc ff gh pq ac bf af bc hu ku lm uu vv⟩

/-- A positive even input gives either an immediate image or
    a second pair of coordinates. -/
theorem op_column_choice (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) :
    CountCover Q e o n ∨
    ∃ u v r s, rc_count Q e o u ∧ Smaller Q e o e u ∧ rc_count Q e o v ∧ Smaller Q e o e v ∧
      am_mul Q e o u u r ∧ am_mul Q e o v v s ∧ IntrinsicSum Q r s n := by
  have hd := rc_succ (count_one w) two
  have odd : ¬ CountDvd Q e o d n := by
    intro dn
    obtain ⟨j,hj,dj⟩ := cd_diff w hd (count_one w) (cd_trans w dx ⟨x,hx,xx⟩) dn ae
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hj dj).1)
  rcases op_column_split w hx nx xx ae with hit|⟨p,q,hp,pe,cover,hq,qe,pq,first,second⟩
  · exact .inl hit
  exact .inr (op_column_second w two odd hp pe cover hq qe pq first second)

/-- A nonrecursive test on the two coordinates alone. -/
theorem op_column_unique (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) :
    CountCover Q e o n ↔
      ∀ u v r s, rc_count Q e o u → Smaller Q e o e u → rc_count Q e o v → Smaller Q e o e v →
        am_mul Q e o u u r → am_mul Q e o v v s → ¬ IntrinsicSum Q r s n := by
  constructor
  · exact fun cover _ _ _ _ hu eu hv ev uu vv rs => op_diagonal w hx xx ae hu eu hv ev uu vv rs cover
  intro miss
  exact (op_column_choice w two hx nx dx xx ae).resolve_right (by
    rintro ⟨u,v,r,s,hu,eu,hv,ev,uu,vv,rs⟩
    exact miss u v r s hu eu hv ev uu vv rs)

#print axioms op_column_second
#print axioms op_column_choice
#print axioms op_column_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
