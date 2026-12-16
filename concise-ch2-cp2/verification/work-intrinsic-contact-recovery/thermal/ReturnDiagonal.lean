import thermal.ReturnLimit
/-! Arbitrary input points. A diagonal response is a scalar at least one.
    Applying the same comparison a second time increases it strictly. -/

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

theorem cube_above (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (pair : Projective.pairing Q e x x a) :
    ∃ y b, Dual Q e true x x y ∧ Plus Q e f a e b ∧
      NormBelow Q e f e y ∧ NormBelow Q e f b y ∧ SquareValue Q e f y := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨b,inc⟩ := ops.sum_exists p.origin (b:=e) (norm_square_fixed p (diagonal_square p anc pair)).1 (.inl rfl)
  have step := ops.commute p.origin inc
  have sa := diagonal_square p anc pair
  have sb := square_sum p anc sa (nonnegative p anc (depth_unit p)) inc
  have eb : NormBelow Q e f e b := ⟨a,sa,step⟩
  obtain ⟨c,sq⟩ := p.product inc.1 inc.1
  obtain ⟨y,cu⟩ := p.product (product_axis sq) inc.1
  have sc := square_product p (unit_central ab) sb sb sq
  have sy := square_product p (unit_central ab) sc sb cu
  have bc := norm_mul p (unit_central ab) sb (p.unit_right inc.1) sq eb
  have cy := norm_mul p (unit_central ab) sc (p.unit_right (product_axis sq)) cu eb
  have by' := norm_trans p anc bc cy
  have mul := p.incidence.projective_times p.moves
  exact ⟨y,b,⟨b,⟨a,pair,(p.incidence.projective_plus p.moves _ _ _).mpr step⟩,
    (show Cube Q e b y from ⟨c,(mul _ _ _).mpr sq,(mul _ _ _).mpr cu⟩)⟩,
    inc,norm_trans p anc eb by',by',sy⟩

theorem rises (law : Repeat.Law K e f o) (x : X) :
    ∃ y z, K x x y ∧ K y y z ∧ Radial (Links K) e y ∧ Radial (Links K) e z ∧
      NormLess (Links K) e y z := by
  have eq : Equivalent (Links K) (Links K) := fun _ _ => Iff.rfl
  have q := Binary.reflect eq law
  have p := q.1.geometry.spine
  have anc := q.1.geometry.anchor
  have ab : Abelian (Links K) e f := (Binary.select _ q).2.2.1
  have ag := (Binary.unique q).mp ⟨eq,law⟩
  obtain ⟨_,_,pair,_⟩ := pair_value p x x
  obtain ⟨y,_,d,_,ey,_,sy⟩ := cube_above p anc ab pair
  have hy := norm_square_fixed p sy
  obtain ⟨t,yy⟩ := p.product hy.1 hy.1
  have yt := norm_mul p (unit_central ab) sy (p.unit_right hy.1) yy ey
  obtain ⟨z,b,d',inc,_,bz,sz⟩ := cube_above p anc ab (line_pair p hy.1 hy yy)
  have tb : NormLess (Links K) e t b :=
    ⟨(norm_test p anc _ _).mpr ⟨e,nonnegative p anc (depth_unit p),inc⟩,
     (norm_strict p inc).mpr p.unit⟩
  exact ⟨y,z,(ag _ _ _).mpr d,(ag _ _ _).mpr d',hy.1,(norm_square_fixed p sz).1,
    norm_strict_left p anc (norm_strict_right p anc yt tb) bz⟩

/-- A strict transitive comparison cannot have a successor at every site
    in an inhabited finite collection. No total order is needed. -/
theorem no_serial {S : X → Prop} (finite : FiniteSites S)
    (R : X → X → Prop) (ir : ∀ x, ¬ R x x)
    (tr : ∀ x y z, R x y → R y z → R x z) :
    (∃ x, S x) → ¬ (∀ x, S x → ∃ y, S y ∧ R x y) := by
  refine finite (fun T => (∃ x, T x) → ¬ (∀ x, T x → ∃ y, T y ∧ R x y)) ?_ ?_
  · rintro ⟨_,bad⟩
    exact bad.elim
  intro T a ih _ _ next
  obtain ⟨b,hb,ab⟩ := next a (.inr rfl)
  have tb : T b := hb.resolve_right (fun eq => ir _ (eq ▸ ab))
  apply ih ⟨b,tb⟩
  intro x tx
  obtain ⟨y,hy,xy⟩ := next x (.inl tx)
  rcases hy with ty|rfl
  · exact ⟨y,ty,xy⟩
  exact ⟨b,tb,tr _ _ _ xy ab⟩

/-- The two diagonal readouts are axial, so equality is decidable even
    without a decision procedure for equality of all original points. -/
theorem separates (law : Repeat.Law K e f o) {S : X → Prop}
    (finite : FiniteSites S) (inh : ∃ x, S x) :
    ∃ x y z, S x ∧ K x x y ∧ K y y z ∧
      (∀ t, S t → ¬ K t t z) ∧ ¬ S y := by
  have q := Binary.reflect (Q:=Links K) (fun _ _ => Iff.rfl) law
  have p := q.1.geometry.spine
  have anc := q.1.geometry.anchor
  have unique := datum_functional ((Repeat.criterion K).mp law).1.datum
  let F := fun x t => ∃ a b, K x x a ∧ K a a b ∧ K t t b
  have test (x t : X) : F x t ∨ ¬ F x t := by
    obtain ⟨a,b,xa,ab,_,rb,_⟩ := rises law x
    obtain ⟨c,_,tc,_,rc,_,_⟩ := rises law t
    rcases axis_split p rb rc with eq|ne
    · exact .inl ⟨a,b,xa,ab,eq.symm ▸ tc⟩
    right
    rintro ⟨u,v,xu,uv,tv⟩
    obtain rfl := unique _ _ _ _ xu xa
    exact ne ((unique _ _ _ _ ab uv).trans (unique _ _ _ _ tv tc))
  have atSite (x : X) := finite.find (F x) (fun t _ => test x t)
  let Missing := fun x => ∀ t, S t → ¬ F x t
  have split (x : X) : Missing x ∨ ¬ Missing x := by
    rcases atSite x with ⟨t,st,h⟩|miss
    · exact .inr (fun no => no _ st h)
    exact .inl miss
  rcases finite.find Missing (fun x _ => split x) with ⟨x,sx,miss⟩|none
  · obtain ⟨y,z,xy,yz,_⟩ := rises law x
    exact ⟨x,y,z,sx,xy,yz,fun t st k => miss _ st ⟨y,z,xy,yz,k⟩,
      fun sy => miss _ sy ⟨y,z,xy,yz,yz⟩⟩
  let R := fun x y => ∃ a b, K x x a ∧ K y y b ∧ NormLess (Links K) e a b
  have ir (x : X) : ¬ R x x := by
    rintro ⟨a,b,ka,kb,lt⟩
    exact lt.2 (unique _ _ _ _ ka kb)
  have tr (x y z : X) : R x y → R y z → R x z := by
    rintro ⟨a,b,xa,yb,lt⟩ ⟨c,d,yc,zd,lt'⟩
    obtain rfl := unique _ _ _ _ yc yb
    exact ⟨_,_,xa,zd,norm_strict_left p anc lt ((norm_test p anc _ _).mp lt'.1)⟩
  apply False.elim
  apply no_serial finite R ir tr inh
  intro x sx
  rcases atSite x with ⟨t,st,u,v,xu,uv,tv⟩|miss
  · obtain ⟨a,b,xa,ab,_,_,lt⟩ := rises law x
    obtain rfl := unique _ _ _ _ xu xa
    obtain rfl := unique _ _ _ _ uv ab
    exact ⟨t,st,_,_,xa,tv,lt⟩
  exact (none x sx miss).elim

#print axioms cube_above
#print axioms rises
#print axioms no_serial
#print axioms separates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth
