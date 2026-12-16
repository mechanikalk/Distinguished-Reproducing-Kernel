import ReturnPureAction

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
/-- The reciprocal extends to zero by the null output clause in rf_inverse. -/
theorem pure_act_reciprocal (p : Spine Q e f o) (rc : Radial Q e c) :
    AxisValue Q e (NativeIncidencePlane.Reciprocal Q e f c) := by
  rcases p.split rc with z | nz
  · have eq := p.pin z
    subst c
    refine ⟨o,rc,.inl ⟨p.origin,p.origin⟩,?_⟩
    rintro w (h | inv)
    · exact p.pin h.2
    exact (p.unit ((p.incidence.rays.single inv
      (p.times_zero_left (product_axes inv).2)).symm ▸ p.origin)).elim
  obtain ⟨w,rw,_,cw,_,uniq⟩ := p.two_sided_inverse rc nz
  exact ⟨w,rw,.inr cw,fun _ h => uniq _ (.inl (h.resolve_left (fun g => nz g.1)))⟩

theorem pure_act_inverse (s : Start Q e f o) (val : rf_value Q (Deflect Q e) e x y c) :
    rf_inverse Q (rf_action Q (Deflect Q e) x y) e z ↔ NativeIncidencePlane.Reciprocal Q e f c z := by
  have p := s.1.spine
  have anc := s.from_contact
  have m := pure_act_pull p anc (cx_ab s) (rf_example p anc) x y
  exact (rf_inverse_iff p anc (cx_ab s) m).trans
    (ev_undo_iff p (cx_ab s) m ((rf_unit p anc (cx_ab s) m).mp val))

/-- Every representative of the negative row gives the same reciprocal. -/
theorem pure_act_partner_iff (s : Start Q e f o) (neg : IntrinsicSum Q x t o)
    (val : rf_value Q (Deflect Q e) e t y c) :
    rf_partner Q (Deflect Q e) e x y z ↔ NativeIncidencePlane.Reciprocal Q e f c z := by
  have p := s.1.spine
  have anc := s.from_contact
  have r := rf_example p anc
  constructor
  · rintro ⟨u,cy,inv⟩
    have row := (negate_bridge p).same_row neg ((rf_cycle_iff p anc r).mp cy)
    have other : rf_value Q (Deflect Q e) e u y c :=
      (pure_act_value_rows s row (fun _ => Iff.rfl)).mp val
    exact (pure_act_inverse s other).mp inv
  intro h
  exact ⟨t,(rf_cycle_iff p anc r).mpr neg,(pure_act_inverse s val).mpr h⟩

theorem pure_act_partner (s : Start Q e f o) (x y : X) :
    AxisValue Q e (rf_partner Q (Deflect Q e) e x y) := by
  have p := s.1.spine
  obtain ⟨t,neg⟩ := (negate_bridge p).left x
  obtain ⟨c,rc,val,_⟩ := pure_act_value s t y
  obtain ⟨z,rz,inv,uniq⟩ := pure_act_reciprocal p rc
  exact ⟨z,rz,(pure_act_partner_iff s neg val).mpr inv,
    fun _ h => uniq _ ((pure_act_partner_iff s neg val).mp h)⟩

/-- Negating the first input turns addition of the pairing into subtraction. -/
theorem pure_act_negative (p : Spine Q e f o) (neg : IntrinsicSum Q x t o)
    (xy : Projective.pairing Q e x y v) (ty : Projective.pairing Q e t y w) :
    Plus Q e f e w a ↔ Plus Q e f v a e := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨i,anti⟩ := op.sum_exists p.origin xy.1 ty.1
  obtain rfl := pair_unique p (add_first p neg xy ty anti) (origin_pair p y)
  have one := op.plus_zero (show Radial Q e e from .inl rfl) p.origin
  have shift {b : X} (sum : Plus Q e f e w b) : Plus Q e f v b e :=
    p.plus_medial (op.commute p.origin (op.plus_zero xy.1 p.origin)) sum
      (op.commute p.origin one) anti one
  refine ⟨shift,?_⟩
  intro diff
  obtain ⟨_,sum⟩ := op.sum_exists p.origin (.inl rfl) ty.1
  exact op.cancel p.origin (shift sum) diff ▸ sum

/-- The same pairing gives the reciprocal of the cubic on the opposite side. -/
theorem pure_act_partner_formula (s : Start Q e f o) :
    rf_partner Q (Deflect Q e) e x y z ↔
      ∃ v a b c, Projective.pairing Q e x y v ∧ Plus Q e f v a e ∧
        Times Q e f a a b ∧ Times Q e f a b c ∧ NativeIncidencePlane.Reciprocal Q e f c z := by
  have p := s.1.spine
  obtain ⟨t,neg⟩ := (negate_bridge p).left x
  constructor
  · intro h
    obtain ⟨c,_,val,_⟩ := pure_act_value s t y
    obtain ⟨_,_,_,ty,sum,aa,ab⟩ := (pure_act_formula s).mp val
    obtain ⟨_,_,xy,_⟩ := pair_value p x y
    exact ⟨_,_,_,c,xy,(pure_act_negative p neg xy ty).mp sum,aa,ab,
      (pure_act_partner_iff s neg val).mp h⟩
  rintro ⟨_,_,_,c,xy,diff,aa,ab,inv⟩
  obtain ⟨_,_,ty,_⟩ := pair_value p t y
  have val : rf_value Q (Deflect Q e) e t y c :=
    (pure_act_formula s).mpr ⟨_,_,_,ty,(pure_act_negative p neg xy ty).mpr diff,aa,ab⟩
  exact (pure_act_partner_iff s neg val).mpr inv

theorem pure_act_partner_rows (s : Start Q e f o) (l : SameRow Q x u) (r : SameRow Q y v) :
    rf_partner Q (Deflect Q e) e x y z ↔ rf_partner Q (Deflect Q e) e u v z := by
  apply (pure_act_partner_formula s).trans
  apply Iff.trans _ (pure_act_partner_formula s).symm
  constructor
  · rintro ⟨_,_,_,_,xy,w⟩
    exact ⟨_,_,_,_,pure_act_pair s.1.spine l r xy,w⟩
  rintro ⟨_,_,_,_,uv,w⟩
  exact ⟨_,_,_,_,pure_act_pair s.1.spine (fun _ => (l _).symm) (fun _ => (r _).symm) uv,w⟩

/-- With the same incidence and unit, every exact action yields the
    same two readings. The witnesses of the action need not be unique. -/
theorem pure_act_agrees (s : Start Q e f o) (g : rf_exact Q A) :
    Agree (rf_value Q A e) (rf_value Q (Deflect Q e) e) ∧
    Agree (rf_partner Q A e) (rf_partner Q (Deflect Q e) e) := by
  have p := s.1.spine
  have anc := s.from_contact
  have ab : Abelian Q e f := cx_ab s
  have r := rf_rule_of p anc ab g
  have values : Agree (rf_value Q A e) (rf_value Q (Deflect Q e) e) := by
    intro x y z
    obtain ⟨v,_,val,uniq⟩ := pure_act_value s x y
    obtain ⟨_,_,_,xy,plus,aa,ac⟩ := (pure_act_formula s).mp val
    have a : rf_value Q A e x y v :=
      pure_act_cube p anc ab r ⟨_,xy,(p.incidence.projective_plus p.moves _ _ _).mpr plus⟩ aa ac
    have m := pure_act_pull p anc ab r x y
    obtain ⟨_,_,_,u⟩ := ev_uniform p ab m
    constructor
    · intro h
      have eq := (u _ ((rf_unit p anc ab m).mp h)).trans (u _ ((rf_unit p anc ab m).mp a)).symm
      subst z
      exact @val
    intro h
    have eq := uniq _ h
    subst z
    exact @a
  refine ⟨values,?_⟩
  intro x y z
  apply exists_congr
  intro t
  have cycle := (rf_cycle_iff p anc r (x:=x) (t:=t)).trans
    (rf_cycle_iff p anc (rf_example p anc)).symm
  obtain ⟨c,_,val,_⟩ := pure_act_value s t y
  have m := pure_act_pull p anc ab r t y
  have measure := (rf_unit p anc ab m).mp ((values t y c).mpr val)
  have inv := (rf_inverse_iff p anc ab m (z:=z)).trans
    ((ev_undo_iff p ab m measure).trans (pure_act_inverse s val).symm)
  exact ⟨fun h => ⟨cycle.mp h.1,inv.mp h.2⟩,fun h => ⟨cycle.mpr h.1,inv.mpr h.2⟩⟩

#print axioms pure_act_reciprocal
#print axioms pure_act_inverse
#print axioms pure_act_partner_iff
#print axioms pure_act_partner
#print axioms pure_act_negative
#print axioms pure_act_partner_formula
#print axioms pure_act_partner_rows
#print axioms pure_act_agrees
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
