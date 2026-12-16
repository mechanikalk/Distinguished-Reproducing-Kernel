import TempReturn
/-! A positive mass divided by a total in [1,2) keeps more than
    half its weight. Read the resulting lower bound at the unit
    comparison using the numeral internal to the recovered ray. -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times Numeral)
open Temperature (Weight)

variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z a b c t w : X} {i j : Nat}

theorem normalize (law : ReturnsAt K e f o) (two : Plus (Links K) e f e e t)
    (lo : NormBelow (Links K) e f e z) (hi : NormLess (Links K) e z t)
    (wt : Weight K e f x i w) :
    ∃ a, Times (Links K) e f z a w ∧ SquareValue (Links K) e f a ∧
      (¬ Origin (Links K) a) ∧ (∀ b, Times (Links K) e f z b w → b=a) ∧
      ∃ v, Times (Links K) e f t a v ∧ NormLess (Links K) e w v := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  obtain ⟨sw,nw⟩ := Temperature.positive law wt
  have nz := Temperature.above_unit p lo
  obtain ⟨_,su,add⟩ := lo
  have sz := square_sum p anc (unit_square p) su add
  obtain ⟨a,ra,az,only⟩ := p.divide_right add.1 nz (norm_square_fixed p sw).1
  have na := Temperature.live_right p (ab az) nw
  have sa := square_remove p (unit_central ab) sz nz (ab az) sw
  obtain ⟨v,at'⟩ := p.product ra two.1
  have le := norm_mul p (unit_central ab) sa az at' ((norm_test p anc _ _).mp hi.1)
  have ne : w ≠ v := fun eq => hi.2 (PencilMoves.cancel_factor p.incidence.rays na (eq ▸ az) at')
  exact ⟨a,ab az,sa,na,fun b h => only b (ab h),v,ab at',(norm_test p anc _ _).mpr le,ne⟩

theorem index_sum (p : Spine Q e f o) (ha : Numeral Q e f i a) (hb : Numeral Q e f j b)
    (add : Plus Q e f a b c) : Numeral Q e f (i+j) c := by
  have op := Seed.moves p.incidence p.moves
  have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr add).1
  induction j generalizing b c with
  | zero => exact (op.single p.origin (op.plus_zero ra hb) add) ▸ ha
  | succ j ih =>
    obtain ⟨d,hd,step⟩ := hb
    have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr step).1
    obtain ⟨u,au⟩ := op.sum_exists p.origin ra rd
    obtain ⟨v,uv⟩ := op.sum_exists p.origin (b:=e) au.1 (.inl rfl)
    exact ⟨u,ih hd au,(op.single p.origin (add_chain p au step uv) add) ▸ uv⟩

theorem index_product (p : Spine Q e f o) (ha : Numeral Q e f i a) (hb : Numeral Q e f j b)
    (mul : Times Q e f a b c) : Numeral Q e f (i*j) c := by
  have ra := (product_axes mul).1
  induction j generalizing b c with
  | zero =>
    have bo := p.pin (show Origin Q b from hb)
    subst b
    exact (p.incidence.rays.single (p.times_zero_right ra) mul) ▸ p.origin
  | succ j ih =>
    obtain ⟨d,hd,step⟩ := hb
    have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr step).1
    obtain ⟨u,au⟩ := p.product ra rd
    exact index_sum p (ih hd au) ha (p.left_dist step au (p.unit_right ra) mul)

/-- K(e,e) = 8, hence 64 times its weight at index 2 equals the unit.
    After normalization, multiplying by 128 still strictly exceeds it. -/
theorem calibration (law : ReturnsAt K e f o) (two : Plus (Links K) e f e e t)
    (lo : NormBelow (Links K) e f e z) (hi : NormLess (Links K) e z t) :
    ∃ w a m v, Weight K e f e 2 w ∧ Times (Links K) e f z a w ∧
      Numeral (Links K) e f 128 m ∧ Times (Links K) e f m a v ∧ NormLess (Links K) e e v := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  have op := Seed.moves p.incidence p.moves
  obtain ⟨r,u,d,dbl,four,eight,_,row,read⟩ := Temperature.first law
  have rt := op.single p.origin dbl two
  subst r
  have one : Numeral (Links K) e f 1 e :=
    ⟨o,p.origin,op.commute p.origin (op.plus_zero (a:=e) (.inl rfl) p.origin)⟩
  have nt := index_sum p one one two
  have nu := index_sum p nt nt four
  have nd := index_sum p nu nu eight
  obtain ⟨w,wt,_⟩ := Temperature.weight law e 2
  obtain ⟨a,za,_,_,_,h,ta,lt⟩ := normalize law two lo hi wt
  obtain ⟨s,pow,sw⟩ := (read 2 w).mp wt
  obtain ⟨ss,es⟩ := Temperature.at_power law row pow
  obtain ⟨b,⟨r',⟨_,re⟩,eb⟩,bd⟩ := pow
  subst r'
  have eq := p.incidence.rays.single eb (p.unit_left eight.1)
  subst b
  have ns := index_product p nd nd bd
  have rs := (product_axes sw).1
  obtain ⟨m,st⟩ := p.product rs two.1
  obtain ⟨v,sh⟩ := p.product rs (PencilMoves.product_axis ta)
  have le := norm_mul p (unit_central ab) ss sw sh ((norm_test p anc _ _).mp lt.1)
  have ne : e ≠ v := by
    intro ev
    subst v
    exact lt.2 (PencilMoves.cancel_factor p.incidence.rays (Temperature.above_unit p es) sw sh)
  exact ⟨w,a,m,v,wt,za,index_product p ns nt st,p.associate st ta sh,
    (norm_test p anc _ _).mpr le,ne⟩

#print axioms normalize
#print axioms index_sum
#print axioms index_product
#print axioms calibration
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
