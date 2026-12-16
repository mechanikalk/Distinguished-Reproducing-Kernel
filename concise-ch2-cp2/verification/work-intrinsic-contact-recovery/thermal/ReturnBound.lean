import ContactRecoveryEntry
/-! An upper bound on a whole stage of comparisons. All inequalities
are witnessed by norms on the recovered ray. -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

theorem nonnegative (p : Spine Q e f o) (anc : Anchor Q e) (mx : Mark Q e x) :
    SquareValue Q e f x := by
  refine mx.induction (fun a => SquareValue Q e f a) ?_ ?_
  · intro a ha
    obtain rfl := p.pin ha
    exact ⟨_,_,adjoint_zero p,p.times_zero_left (zero_axis p.origin)⟩
  intro a b _ sa inc
  exact square_sum p anc sa ⟨_,_,adjoint_unit p,p.unit_left (.inl rfl)⟩
    ((p.incidence.projective_plus p.moves _ _ _).mp inc)

theorem increase (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (mx : Mark Q e x) (xx : Times Q e f x x a) : NormBelow Q e f x a := by
  rcases Seed.mark_cases mx with ho|⟨b,mb,step⟩
  · obtain rfl := p.pin ho
    obtain rfl := p.incidence.rays.single xx (p.times_zero_left (zero_axis p.origin))
    exact norm_refl p (zero_axis p.origin)
  have lo : NormBelow Q e f e x := ⟨b,nonnegative p anc mb,
    (Seed.moves p.incidence p.moves).commute p.origin
      ((p.incidence.projective_plus p.moves _ _ _).mp step)⟩
  exact norm_mul p (unit_central ab) (nonnegative p anc mx) (p.unit_right mx.radial) xx lo

theorem products (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (mx : Mark Q e x) (mv : Mark Q e v) (xu : NormBelow Q e f x u)
    (yv : NormBelow Q e f y v) (xy : Times Q e f x y a) (uv : Times Q e f u v b) :
    NormBelow Q e f a b := by
  obtain ⟨_,xv⟩ := p.product mx.radial mv.radial
  exact norm_trans p anc
    (norm_mul p (unit_central ab) (nonnegative p anc mx) xy xv yv)
    (norm_mul p (unit_central ab) (nonnegative p anc mv) (ab xv) (ab uv) xu)

/-- On the generated marks the compact comparison is exactly (1+xy)³. -/
theorem evaluate (p : Spine Q e f o) (mx : Mark Q e x) (my : Mark Q e y)
    (xy : Times Q e f x y a) (step : Plus Q e f e a b)
    (sq : Times Q e f b b c) (cu : Times Q e f c b z) :
    Dual Q e true x y z ∧ Mark Q e z := by
  have g := p.incidence.projective_times p.moves
  have mb := mark_add p (depth_unit p) (mark_mul p mx my xy) step
  exact ⟨⟨b,⟨a,line_pair p mx.radial (mark_fixed p my) xy,
    (p.incidence.projective_plus p.moves _ _ _).mpr step⟩,
    (show Cube Q e b z from ⟨_,(g _ _ _).mpr sq,(g _ _ _).mpr cu⟩)⟩,
    mark_mul p (mark_mul p mb mb sq) mb cu⟩

/-- The largest old label m has a diagonal response strictly above m.
    The same response bounds every pair of old labels. -/
theorem bound (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (mm : Mark Q e m) :
    ∃ w, Dual Q e true m m w ∧ Mark Q e w ∧ NormLess Q e m w ∧
      ∀ x y z, Mark Q e x → Mark Q e y → NormBelow Q e f x m → NormBelow Q e f y m →
        Dual Q e true x y z → Mark Q e z ∧ NormBelow Q e f z w := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨a,aa⟩ := p.product mm.radial mm.radial
  obtain ⟨b,inc⟩ := ops.sum_exists p.origin (a:=e) (.inl rfl) (product_axis aa)
  obtain ⟨c,bb⟩ := p.product inc.1 inc.1
  obtain ⟨w,cb⟩ := p.product (product_axis bb) inc.1
  have ma := mark_mul p mm mm aa
  have mb := mark_add p (depth_unit p) ma inc
  have mc := mark_mul p mb mb bb
  obtain ⟨diag,mw⟩ := evaluate p mm mm aa inc bb cb
  have lt : NormLess Q e a b := ⟨(norm_test p anc _ _).mpr
    ⟨_,nonnegative p anc (depth_unit p),ops.commute p.origin inc⟩,
    (norm_strict p (ops.commute p.origin inc)).mpr p.unit⟩
  have cw := norm_mul p (unit_central ab) (nonnegative p anc mc)
    (p.unit_right mc.radial) cb ⟨a,nonnegative p anc ma,inc⟩
  refine ⟨w,diag,mw,norm_strict_left p anc
    (norm_strict_right p anc (increase p anc ab mm aa) lt)
    (norm_trans p anc (increase p anc ab mb bb) cw),?_⟩
  intro x y z mx my xm ym entry
  obtain ⟨d,xy⟩ := p.product mx.radial my.radial
  obtain ⟨r,ed⟩ := ops.sum_exists p.origin (a:=e) (.inl rfl) (product_axis xy)
  obtain ⟨s,rr⟩ := p.product ed.1 ed.1
  obtain ⟨_,sr⟩ := p.product (product_axis rr) ed.1
  obtain ⟨v,mv⟩ := evaluate p mx my xy ed rr sr
  obtain ⟨_,⟨_,pair,add⟩,cube⟩ := entry
  obtain rfl := pair_unique p pair (line_pair p mx.radial (mark_fixed p my) xy)
  obtain rfl := ops.single p.origin ((p.incidence.projective_plus p.moves _ _ _).mp add) ed
  obtain ⟨_,sq,cu⟩ := (show Cube Q e _ z from cube)
  have mul := p.incidence.projective_times p.moves
  obtain rfl := p.incidence.rays.single ((mul _ _ _).mp sq) rr
  obtain rfl := p.incidence.rays.single ((mul _ _ _).mp cu) sr
  have mr := mark_add p (depth_unit p) (mark_mul p mx my xy) ed
  have rb := (norm_add_iff p ed inc).mpr (products p anc ab mx mm xm ym xy aa)
  have sc := products p anc ab mr mb rb rb rr bb
  exact ⟨mv,products p anc ab (mark_mul p mr mr rr) mb sc rb sr cb⟩

#print axioms nonnegative
#print axioms increase
#print axioms products
#print axioms evaluate
#print axioms bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth
