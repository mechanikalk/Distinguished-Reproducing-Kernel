import TempReturn

/-! A test for cooling using the weights of a single retained unit.
The same test controls every positive mark, even one changing with the stage. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
open Seed Direction Generation Continuity AreaLaw Growth Release Temperature
open NativeIncidencePlane (Origin Radial Plus Times Power)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {K : X → X → X → Prop} {e f o x d m w z : X} {h i j : Nat}
variable {A B : Nat → Nat}

/-- The converse comparison to Temperature.comparison. If i/j ≤ h,
then a represented weight satisfies 1 ≤ d^h w. -/
theorem warm_bound (law : ReturnsAt K e f o) (hj : 1 ≤ j) (le : i ≤ h*j)
    (resp : Temperature.Response K e f x i j w) (row : K x x d)
    (pow : Power (Links K) e f d h m) (mw : Times (Links K) e f m w z) :
    NormBelow (Links K) e f e z := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨sw,_,u,v,out,du,wv,bal⟩ := resp
  obtain rfl := datum_functional law.datum _ _ _ _ out row
  obtain ⟨sd,ed,_⟩ := diagonal law row
  obtain ⟨t,pt,rt,_⟩ := powers p (product_axes mw).1 j
  obtain ⟨a,pa,at'⟩ := rational_prefix p anc ab sd ed le (multiply_exponents p pow pt)
  obtain ⟨_,_,_,only⟩ := powers p (norm_square_fixed p sd).1 i
  obtain rfl := (only a pa).trans (only u du).symm
  obtain ⟨_,tv⟩ := p.product rt (product_axes bal).2
  have lb := norm_mul p (unit_central ab) (rational_nonnegative p ab sw wv)
    (ab bal) (ab tv) at'
  have sz := square_product p (unit_central ab) (at_power law row pow).1 sw mw
  exact rational_lower_reflect p anc ab sz hj (rational_product p ab (ab mw) pt wv tv) lb

/-- Along a represented schedule with T = B/(2A), loss at the unit
is equivalent to eventually crossing every reciprocal threshold.
The necessity uses the actual marks 8^h from the unit's compact row. -/
theorem unit_cooling_iff (law : ReturnsAt K e f o)
    (sched : ∀ n, 1 ≤ B n ∧ B n ≤ A n ∧ ∃ w, Temperature.Response K e f e (A n) (B n) w) :
    (∀ m, Mark (Links K) e m → ∃ N : Nat, ∀ n, N ≤ n →
      ∀ w, Temperature.Response K e f e (A n) (B n) w →
        ∃ z, Times (Links K) e f m w z ∧ NormLess (Links K) e z e) ↔
    (∀ h : Nat, ∃ N : Nat, ∀ n, N ≤ n → h * B n ≤ A n) := by
  obtain ⟨p,anc,_,_⟩ := geometry law
  constructor
  · intro loss h
    obtain ⟨_,_,d,two,four,eight,_,row,_⟩ := Temperature.first law
    have mt := mark_add p (depth_unit p) (depth_unit p) two
    have mu := mark_add p mt mt four
    have md := mark_add p mu mu eight
    obtain ⟨m,pm,_,_⟩ := powers p md.radial h
    obtain ⟨N,small'⟩ := loss m (marked_power p md pm)
    refine ⟨N,?_⟩
    intro n late
    obtain ⟨hj,_,w,resp⟩ := sched n
    obtain ⟨z,mw,lt⟩ := small' n late w resp
    exact Nat.le_of_not_gt fun gt => lt.2 (norm_antisymm p ((norm_test p anc _ _).mp lt.1)
      (warm_bound law hj (Nat.le_of_lt gt) resp row pm mw))
  intro cold' m mk
  obtain ⟨h,test⟩ := uniform_cold law mk
  obtain ⟨N,late⟩ := cold' h
  exact ⟨N,fun n hn w => test _ _ (sched n).1 (late n hn) o e w (law.1.1 o)⟩

/-- A positive mark is a successor. This gives 1 ≤ x ≤ x²,
so the compact diagonal is at least two without a bound assumption. -/
theorem marked_twice (law : ReturnsAt K e f o) (mx : Mark (Links K) e x)
    (nx : ¬ Origin (Links K) x) (row : K x x d) {t : X}
    (dbl : Plus (Links K) e f e e t) : NormBelow (Links K) e f t d := by
  obtain ⟨p,anc,ab,ag⟩ := geometry law
  have op := Seed.moves p.incidence p.moves
  obtain ⟨u,mu,inc⟩ := (Seed.mark_cases mx).resolve_left nx
  have ex : NormBelow (Links K) e f e x := ⟨u,Growth.nonnegative p anc mu,
    op.commute p.origin ((p.incidence.projective_plus p.moves _ _ _).mp inc)⟩
  have sx := Growth.nonnegative p anc mx
  obtain ⟨_,xx⟩ := p.product mx.radial mx.radial
  have exx := norm_trans p anc ex (norm_mul p (unit_central ab) sx (p.unit_right mx.radial) xx ex)
  obtain ⟨_,_,val,add,_,bd,_⟩ := cube_above p anc ab (line_pair p mx.radial (norm_square_fixed p sx) xx)
  obtain rfl := datum_functional law.datum _ _ _ _ row ((ag _ _ _).mpr val)
  exact norm_trans p anc ((norm_add_iff p dbl (op.commute p.origin add)).mpr exx) bd

/-- The threshold depends on the tolerance alone. The input may be
any positive mark, whether or not it is itself a diagonal output. -/
theorem marked_uniform (law : ReturnsAt K e f o) (mk : Mark (Links K) e m) :
    ∃ h : Nat, ∀ i j : Nat, 1 ≤ j → h*j ≤ i →
      ∀ x w, Mark (Links K) e x → ¬ Origin (Links K) x →
        Temperature.Response K e f x i j w →
          ∃ z, Times (Links K) e f m w z ∧ NormLess (Links K) e z e := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨h,est⟩ := escape p anc mk
  refine ⟨h,?_⟩
  intro i j hj le x w mx nx resp
  obtain ⟨d,_,row,_⟩ := Release.rises law x
  obtain ⟨b,pow,rb,_⟩ := powers p (norm_square_fixed p (diagonal law row).1).1 h
  obtain ⟨_,wb⟩ := p.product (norm_square_fixed p resp.1).1 rb
  apply small p anc ab _ resp.1 (responsive law hj resp) wb (comparison law hj le resp row pow wb)
  refine est h Nat.le.refl (Power (Links K) e f d) (fun _ _ pr => (at_power law row pr).2) ?_ b pow
  rintro k y ⟨v,pr,vy⟩
  obtain ⟨sv,ev⟩ := at_power law row pr
  have op := Seed.moves p.incidence p.moves
  have re : Radial (Links K) e e := .inl rfl
  have rv := (product_axes vy).1
  obtain ⟨_,dbl⟩ := op.sum_exists p.origin re re
  obtain ⟨_,vt⟩ := p.product rv dbl.1
  have vv := p.left_dist dbl (p.unit_right rv) (p.unit_right rv) vt
  obtain ⟨z,vz⟩ := op.sum_exists p.origin rv re
  exact ⟨v,z,pr,vz,norm_trans p anc ((norm_add_iff p vz vv).mpr ev)
    (norm_mul p (unit_central ab) sv vt vy (marked_twice law mx nx row dbl))⟩

/-- Loss at the unit and uniform loss over all positive marks coincide.
Only the unit needs to have a represented weight at every stage. -/
theorem marked_cooling_iff (law : ReturnsAt K e f o)
    (sched : ∀ n, 1 ≤ B n ∧ B n ≤ A n ∧ ∃ w, Temperature.Response K e f e (A n) (B n) w) :
    (∀ m, Mark (Links K) e m → ∃ N : Nat, ∀ n, N ≤ n →
      ∀ x w, Mark (Links K) e x → ¬ Origin (Links K) x →
        Temperature.Response K e f x (A n) (B n) w →
          ∃ z, Times (Links K) e f m w z ∧ NormLess (Links K) e z e) ↔
    (∀ h : Nat, ∃ N : Nat, ∀ n, N ≤ n → h * B n ≤ A n) := by
  constructor
  · intro loss
    apply (unit_cooling_iff law sched).mp
    intro m mk
    obtain ⟨N,test⟩ := loss m mk
    have p := (geometry law).1
    exact ⟨N,fun n hn w => test n hn e w (depth_unit p) p.unit⟩
  intro cold' m mk
  obtain ⟨h,test⟩ := marked_uniform law mk
  obtain ⟨N,late⟩ := cold' h
  exact ⟨N,fun n hn => test _ _ (sched n).1 (late n hn)⟩

#print axioms warm_bound
#print axioms unit_cooling_iff
#print axioms marked_twice
#print axioms marked_uniform
#print axioms marked_cooling_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
