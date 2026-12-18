import RHDefectGap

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

variable {g h A B C D₀ E F G H I J N R S T U V W Y Z : X}

/-- On a root vector, exchanging the two coordinates preserves the
    incidence column exactly when the two roots are adjoints.
    Positivity excludes the otherwise possible negative diagonal. -/
theorem root_exchange_iff (w : rw_marked Q e o f M D P)
    (pos : ro_positive Q e o n) (rv : Aligned Q e v)
    (uv : am_mul Q e o u v n) (up : am_star Q e o u p) :
    SamePolar Q e o true v p p v ↔ am_star Q e o u v := by
  have ru := ad_axis w uv
  have rp := am_star_axis w (am_star_rev w up)
  have rn := am_closed w uv rv
  have nu : ¬ SameRow Q u o := fun eq => pos.2 ((am_zero w uv).mpr (.inl eq))
  obtain ⟨b,ub,_⟩ := am_total w ru p
  have rb := am_closed w ub rp
  constructor
  · intro same
    have left := polar_of_multiple (sign:=true) w rv nu uv ub
    have right := polar_of_multiple (sign:=true) w rp nu ub uv
    have fold : SamePolar Q e o true n b b n := fun c z =>
      (left c z).symm.trans ((same c z).trans (right c z))
    obtain ⟨l,_,ln,lb⟩ := (polar_row_iff w rn rb).mp fold
    obtain ⟨_,nn,_⟩ := am_total w rn n
    obtain ⟨_,bb,_⟩ := am_total w rb b
    have eq := az_actions w (ap_star_add w) (aq_comm w lb rb) nn (aq_comm w ln rn) bb
    have nb := (rr_square_split w (am_move w nn am_refl am_refl eq) bb).resolve_right
      (fun h => pos.2 (ro_proper w pos.1 (rr_norm w up ub) h).1)
    exact am_star_move w up am_refl ((am_cancel w nu ub uv).mpr (am_rev nb))
  intro adj
  have pv := am_star_congr w up adj am_refl
  exact fun _ _ => ⟨fun h => hs_move w h am_refl am_refl (am_rev pv) pv,
    fun h => hs_move w h am_refl am_refl pv (am_rev pv)⟩

/-- q and p are the two actual compact quadrances. The disjunction
    tests equality of minima. The conjunction tests their joint zero. -/
def IncidenceProduct (Q : X → X → Prop) (e o a b c d s t : X) : Prop :=
  (∃ g q u p v W, IntrinsicSum Q t g s ∧ hs_read Q e o true a b c d q u ∧
    hs_read Q e o true a b d c p v ∧ am_mul Q e o g g W ∧ am_mul Q e o q p W) ∧
  (s = t ↔ SamePolar Q e o true a b c d ∨ SamePolar Q e o true a b d c) ∧
  ((s = o ∧ t = o) ↔ SamePolar Q e o true a b c d ∧ SamePolar Q e o true a b d c)

theorem column_alternatives (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rt : Aligned Q e t) (tg : IntrinsicSum Q t g s)
    (direct : hs_read Q e o true a b c d q u) (swapped : hs_read Q e o true a b d c p v)
    (gg : am_mul Q e o g g W) (qp : am_mul Q e o q p W)
    (fixed : t = o ↔ SamePolar Q e o true c d d c) :
    IncidenceProduct Q e o a b c d s t := by
  have eq : s = t ↔ SamePolar Q e o true a b c d ∨ SamePolar Q e o true a b d c := by
    have left := compact_column_iff w direct
    have right := compact_column_iff w swapped
    exact (gap_zero_iff w pin rt tg gg qp).trans
      ⟨fun h => h.elim (fun l => .inl (left.mp l)) (fun r => .inr (right.mp r)),
        fun h => h.elim (fun l => .inl (left.mpr l)) (fun r => .inr (right.mpr r))⟩
  refine ⟨⟨g,q,u,p,v,W,tg,direct,swapped,gg,qp⟩,eq,?_,?_⟩
  · rintro ⟨so,to'⟩
    have fold := fixed.mp to'
    rcases eq.mp (so.trans to'.symm) with one|two
    · exact ⟨one,fun x y => (one x y).trans (fold x y)⟩
    exact ⟨fun x y => (two x y).trans (fold x y).symm,two⟩
  rintro ⟨one,two⟩
  have zero := fixed.mpr (fun x y => (one x y).symm.trans (two x y))
  exact ⟨(eq.mpr (.inl one)).trans zero,zero⟩

/-- Return from the real representatives to the original root points,
    using one scale per split in both orders. -/
theorem incidence_product (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pn : ro_positive Q e o n) (pm : ro_positive Q e o m)
    (uv : am_mul Q e o u v n) (xy : am_mul Q e o x y m)
    (up : am_star Q e o u p) (xl : am_star Q e o x l)
    (xx : hs_pair Q e o true v p v p i) (yy : hs_pair Q e o true y l y l j)
    (div : hs_div Q e o i n H) (frac : hs_div Q e o j m J)
    (first : DefectScale Q e o t H) (second : DefectScale Q e o s J)
    (zt : t = o ↔ am_star Q e o u v) :
    IncidenceProduct Q e o y l v p s t := by
  have nn := ro_self w pn.1
  have mm := ro_self w pm.1
  obtain ⟨b,_,_,nu,ub,bb,nb,one,hk⟩ := root_frame w pn.2 uv up xx div
  obtain ⟨d,_,_,nx,xd,dd,md,two,jh⟩ := root_frame w pm.2 xy xl yy frac
  obtain ⟨_,_,_,_,_,_,tg,qa,qb,gg,qp⟩ :=
    real_gap_product w first second mm dd nn bb md nb two one hk jh pm.2 pn.2
  exact column_alternatives w pin first.1 tg
    ((hs_projective w nx nu xy xd uv ub).mpr qa)
    ((hs_projective w nx nu xy xd ub uv).mpr qb)
    gg qp (zt.trans (root_exchange_iff w pn (hs_args w xx).1 uv up).symm)

/-- Every pair of splits has actual attained minima, a bisector test
    at the common pole, and the incidence product on the same points. -/
def SplitComparison (Q : X → X → Prop) (e o h n m : X) : Prop :=
  ∀ u v x y, Aligned Q e v → Aligned Q e y → am_mul Q e o u v n → am_mul Q e o x y m →
    ∃ p l q t r s, am_star Q e o u p ∧ am_star Q e o x l ∧
      hs_read Q e o true v p e h q t ∧ hs_read Q e o true y l e h r s ∧
      PolarMinimum Q e o v p e h q t ∧ PolarMinimum Q e o y l e h r s ∧
      (t = o ↔ am_star Q e o u v) ∧ (s = o ↔ am_star Q e o x y) ∧
      (BisectorValue Q e o true e h y l v p o ↔ s = t) ∧
      EnergyBisector Q e o h n m v p y l ∧ IncidenceProduct Q e o y l v p s t

theorem split_comparison (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (em : IntrinsicSum Q e h o) (pn : ro_positive Q e o n) (pm : ro_positive Q e o m) :
    SplitComparison Q e o h n m := by
  intro u v x y rv ry uv xy
  obtain ⟨p,_,q,t,_,_,_,_,_,_,up,xx,left,mt,_,_,_,_,_,_,div,_,_,first,zt⟩ :=
    defect_minimum w pin em pn.1 pn.2 u v rv uv
  obtain ⟨l,_,r,s,_,_,_,_,_,_,xl,yy,right,ms,_,_,_,_,_,_,frac,_,_,second,zs⟩ :=
    defect_minimum w pin em pm.1 pm.2 x y ry xy
  exact ⟨p,l,q,t,r,s,up,xl,left,right,mt,ms,zt,zs,
    bisector_iff w pin (hs_read_swap w right) (hs_read_swap w left),
    energy_bisector w em pn pm xx yy div frac left right first second,
    incidence_product w pin pn pm uv xy up xl xx yy div frac first second zt⟩

#print axioms root_exchange_iff
#print axioms IncidenceProduct
#print axioms column_alternatives
#print axioms incidence_product
#print axioms SplitComparison
#print axioms split_comparison
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
