import TempThreshold

/-! Reading the temperature T = j/(2i) on the recovered ray.
The factor two uses addition of the same point to itself.
Neither an ordered field nor a rational-number carrier is imported. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times Numeral)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Growth Release

variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z a b c d t : X} {i j : Nat}

/-- Numeral steps pick unique marks without a simultaneous choice of points. -/
theorem index_value (p : Spine Q e f o) (i : Nat) :
    ∃ x, Numeral Q e f i x ∧ Mark Q e x ∧ ∀ y, Numeral Q e f i y → y=x := by
  induction i with
  | zero => exact ⟨o,p.origin,Mark.zero p.origin,fun _ h => p.pin h⟩
  | succ i ih =>
    obtain ⟨x,num,mk,only⟩ := ih
    have op := Seed.moves p.incidence p.moves
    obtain ⟨y,step⟩ := op.sum_exists p.origin (b:=e) mk.radial (.inl rfl)
    refine ⟨y,⟨x,num,step⟩,mark_add p mk (depth_unit p) step,?_⟩
    rintro z ⟨u,hu,add⟩
    exact op.single p.origin ((only _ hu) ▸ add) step

theorem index_le (p : Spine Q e f o) (anc : Anchor Q e) (hx : Numeral Q e f i x)
    (hy : Numeral Q e f j y) (le : i ≤ j) : NormBelow Q e f x y := by
  induction le generalizing y with
  | refl =>
    obtain ⟨_,_,mk,only⟩ := index_value p i
    obtain rfl := only _ hx
    obtain rfl := only _ hy
    exact norm_refl p mk.radial
  | step _ ih =>
    obtain ⟨u,hu,add⟩ := hy
    exact norm_trans p anc (ih hu) ⟨e,unit_square p,add⟩

theorem index_order (p : Spine Q e f o) (anc : Anchor Q e) (hx : Numeral Q e f i x)
    (hy : Numeral Q e f j y) : NormLess Q e x y ↔ i < j := by
  constructor
  · intro lt
    apply Nat.lt_of_not_ge
    intro le
    exact lt.2 (norm_antisymm p ((norm_test p anc _ _).mp lt.1) (index_le p anc hy hx le))
  intro lt
  cases j with
  | zero => exact (Nat.not_succ_le_zero i lt).elim
  | succ j =>
    obtain ⟨u,hu,add⟩ := hy
    exact norm_strict_right p anc (index_le p anc hx hu (Nat.le_of_succ_le_succ lt))
      ⟨(norm_test p anc _ _).mpr ⟨e,unit_square p,add⟩,(norm_strict p add).mpr p.unit⟩

theorem index_positive (p : Spine Q e f o) (anc : Anchor Q e) (hx : Numeral Q e f i x)
    (pos : 1 ≤ i) : SquareValue Q e f x ∧ ¬ Origin Q x := by
  obtain ⟨_,_,mk,only⟩ := index_value p i
  obtain rfl := only _ hx
  have ox := (index_order p anc (i:=0) (x:=o) p.origin hx).mpr pos
  exact ⟨nonnegative p anc mk,fun h => ox.2 (p.pin h).symm⟩

/-- The relational graph of the scalar temperature for a response
    whose two natural exponents are i and j. -/
def ScaleAt (K : X → X → X → Prop) (e f : X) (i j : Nat) (t : X) :=
  ∃ a b z, Numeral (Links K) e f i a ∧ Numeral (Links K) e f j b ∧
    Plus (Links K) e f t t z ∧ Times (Links K) e f a z b

/-- The scalar comparison uses A * (T+T) = B, where A and B are the
    numerals representing i and j. Equality is exactly the critical case. -/
theorem scale_order (law : ReturnsAt K e f o) (hi : 1 ≤ i)
    (ha : Numeral (Links K) e f i a) (hb : Numeral (Links K) e f j b)
    (az : Times (Links K) e f a z b) :
    (Decays K e f i j ↔ NormLess (Links K) e z e) ∧ (z=e ↔ j=i) := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨sa,na⟩ := index_positive p anc ha hi
  have ae := p.unit_right (product_axes az).1
  have le := norm_mul_iff p (unit_central ab) sa na az ae
  have eq : z=e ↔ b=a :=
    ⟨fun h => p.incidence.rays.single (h ▸ az) ae,
      fun h => PencilMoves.cancel_factor p.incidence.rays na (h ▸ az) ae⟩
  refine ⟨(sharp law).trans ((index_order p anc hb ha).symm.trans ?_),eq.trans ?_⟩
  · exact and_congr ((norm_test p anc _ _).trans (le.trans (norm_test p anc _ _).symm))
      (not_congr eq.symm)
  constructor
  · intro h
    exact Nat.le_antisymm
      (Nat.le_of_not_gt fun lt => ((index_order p anc ha hb).mpr lt).2 h.symm)
      (Nat.le_of_not_gt fun lt => ((index_order p anc hb ha).mpr lt).2 h)
  rintro rfl
  obtain ⟨_,_,_,only⟩ := index_value p j
  exact (only _ hb).trans (only _ ha).symm

/-- For all positive exponents the table supplies a unique positive
    temperature. Shell decay recovers the open upper bound 2T < 1. -/
theorem scale (law : ReturnsAt K e f o) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ∃ t z, ScaleAt K e f i j t ∧ SquareValue (Links K) e f t ∧
      (¬ Origin (Links K) t) ∧ Plus (Links K) e f t t z ∧
      (Decays K e f i j ↔ NormLess (Links K) e z e) ∧ (z=e ↔ j=i) ∧
      ∀ u, ScaleAt K e f i j u → u=t := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨a,ha,ma,onlyA⟩ := index_value p i
  obtain ⟨b,hb,mb,onlyB⟩ := index_value p j
  obtain ⟨sa,na⟩ := index_positive p anc ha hi
  obtain ⟨sb,nb⟩ := index_positive p anc hb hj
  obtain ⟨z,rz,za,_⟩ := p.divide_right ma.radial na mb.radial
  have nz := live_right p (ab za) nb
  have sz := square_remove p (unit_central ab) sa na (ab za) sb
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨d,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re re
  have se := unit_square p
  have sd := square_sum p anc se se two
  have nd := norm_sum_live p se se p.unit two
  obtain ⟨t,rt,td,only⟩ := p.divide_right two.1 nd rz
  have nt := live_right p (ab td) nz
  have st := square_remove p (unit_central ab) sd nd (ab td) sz
  have dbl := p.left_dist two (p.unit_right rt) (p.unit_right rt) td
  obtain ⟨crit,eq⟩ := scale_order law hi ha hb (ab za)
  refine ⟨t,z,⟨a,b,z,ha,hb,dbl,ab za⟩,st,nt,dbl,crit,eq,?_⟩
  rintro u ⟨a',b',z',ha',hb',plus,mul⟩
  obtain rfl := onlyA _ ha'
  obtain rfl := onlyB _ hb'
  obtain rfl := PencilMoves.cancel_factor p.incidence.rays na mul (ab za)
  have ru := ((p.incidence.projective_plus p.moves _ _ _).mpr plus).1
  obtain ⟨v,uv⟩ := p.product ru two.1
  have add := p.left_dist two (p.unit_right ru) (p.unit_right ru) uv
  exact only _ (p.incidence.single p.moves add plus ▸ uv)

#print axioms index_value
#print axioms index_le
#print axioms index_order
#print axioms index_positive
#print axioms ScaleAt
#print axioms scale_order
#print axioms scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
