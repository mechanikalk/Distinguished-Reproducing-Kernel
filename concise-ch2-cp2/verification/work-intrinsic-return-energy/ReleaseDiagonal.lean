import ReleaseBatch
/-! Exact reproduction alone supplies the comparisons needed for growth.
   These results do not depend on convergence of scripts. -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth

variable {S : X → Prop}

theorem geometry (r : ReturnsAt K e f o) :
    Spine (Links K) e f o ∧ Anchor (Links K) e ∧ Abelian (Links K) e f ∧
    Agree K (Dual (Links K) e true) := by
  have d := links_tests r.datum
  have g := d.1.geometry
  exact ⟨g.spine,g.anchor,dilation_order g.spine g.anchor d.2,
    (tests_unique d r.datum (datum_links r.datum)).2⟩

theorem rises (law : ReturnsAt K e f o) (x : X) :
    ∃ y z, K x x y ∧ K y y z ∧ Radial (Links K) e y ∧ Radial (Links K) e z ∧
      NormLess (Links K) e y z := by
  obtain ⟨p,anc,ab,ag⟩ := geometry law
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

/-- The two diagonal readouts are axial, so equality is decidable even
    without a decision procedure for equality of all original points. -/
theorem separates (law : ReturnsAt K e f o) {S : X → Prop}
    (finite : (∀ P : (X → Prop) → Prop, P (fun _ => False) →
    (∀ A a, P A → P (fun b => A b ∨ b=a)) → P S)) (inh : ∃ x, S x) :
    ∃ x y z, S x ∧ K x x y ∧ K y y z ∧
      (∀ t, S t → ¬ K t t z) ∧ ¬ S y := by
  obtain ⟨p,anc,_,_⟩ := geometry law
  have unique := datum_functional law.datum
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
  have atSite (x : X) := search finite (F x) (fun t _ => test x t)
  let Missing := fun x => ∀ t, S t → ¬ F x t
  have split (x : X) : Missing x ∨ ¬ Missing x := by
    rcases atSite x with ⟨t,st,h⟩|miss
    · exact .inr (fun no => no _ st h)
    exact .inl miss
  rcases search finite Missing (fun x _ => split x) with ⟨x,sx,miss⟩|none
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
  apply no_cycle finite R ir tr inh
  intro x sx
  rcases atSite x with ⟨t,st,u,v,xu,uv,tv⟩|miss
  · obtain ⟨a,b,xa,ab,_,_,lt⟩ := rises law x
    obtain rfl := unique _ _ _ _ xu xa
    obtain rfl := unique _ _ _ _ uv ab
    exact ⟨t,st,_,_,xa,tv,lt⟩
  exact (none x sx miss).elim

theorem finite_next (law : ReturnsAt K e f o) (fs : Batch S) :
    Batch (Growth.Step K S) := by
  obtain ⟨p,anc,ab,ag⟩ := geometry law
  have row (x : X) (B : X → Prop) (fb : Batch B) :
      Batch (fun z => B z ∨ ∃ y, S y ∧ K x y z) := by
    apply gather (K x) fs fb
    intro y C fc
    obtain ⟨u,_,d,only⟩ := Polar.dual_value p anc ab true x y
    apply reindex (insert u fc)
    intro z
    exact ⟨fun v => v.imp id (fun k => only _ ((ag _ _ _).mp k)),
      fun v => v.imp id (fun (h : z=u) => h.symm ▸ (ag x y u).mpr d)⟩
  apply reindex (gather (fun x z => ∃ y, S y ∧ K x y z) fs fs row)
  intro z
  constructor
  · rintro (sz|⟨x,y,sx,sy,k⟩)
    · exact .inl sz
    exact .inr ⟨x,sx,y,sy,k⟩
  rintro (sz|⟨x,sx,y,sy,k⟩)
  · exact .inl sz
  exact .inr ⟨x,y,sx,sy,k⟩

/-- Every finite nonempty collection has a genuinely new diagonal value.
    Even the second readout at that value differs from all old diagonal
    readouts. An arbitrary returned graph in exact agreement gives the same result. -/
theorem finite_return (law : ReturnsAt K e f o) (ag : Agree K L)
    (fs : Batch S) (inh : ∃ x, S x) :
    Batch (Growth.Step K S) ∧
    (∀ x y z, S x → S y → S z → (Growth.Seen L (Growth.Step K S) x y z ↔ Growth.Seen K S x y z)) ∧
    ∃ x y z, S x ∧ ¬ S y ∧ Growth.Seen K (Growth.Step K S) x x y ∧
      Growth.Seen L (Growth.Step K S) x x y ∧ L y y z ∧ (∀ t, S t → ¬ L t t z) := by
  refine ⟨finite_next law fs,?_,?_⟩
  · intro x y z sx sy sz
    exact ⟨fun h => ⟨sx,sy,sz,(ag _ _ _).mpr h.2.2.2⟩,
      fun h => ⟨.inl sx,.inl sy,.inl sz,(ag _ _ _).mp h.2.2.2⟩⟩
  obtain ⟨U,fu,h⟩ := fs
  obtain ⟨a,sa⟩ := inh
  obtain ⟨x,y,z,ux,k,d,miss,ny⟩ := separates law fu ⟨a,(h _).mp sa⟩
  have sx := (h _).mpr ux
  have sy : Growth.Step K S y := .inr ⟨x,x,sx,sx,k⟩
  exact ⟨x,y,z,sx,fun v => ny ((h _).mp v),⟨.inl sx,.inl sx,sy,k⟩,
    ⟨.inl sx,.inl sx,sy,(ag _ _ _).mp k⟩,(ag _ _ _).mp d,
    fun t st g => miss _ ((h _).mp st) ((ag _ _ _).mpr g)⟩


#print axioms geometry
#print axioms rises
#print axioms separates
#print axioms finite_next
#print axioms finite_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
