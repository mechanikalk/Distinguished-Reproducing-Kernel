import JointEntry
import AxisReal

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
variable {e f o : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn PolarCode Ordered Positive ScriptSign
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

local notation "V" => (Rc × Rc)
local notation "W" => (Rc × Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "mul" => polar_code_mul
local notation "add" => polar_code_add
local notation "neg" => polar_code_neg
local notation "star" => polar_code_star

variable {c : Bool}

/-- In the compact square the two signs cancel against
    the reversal of the hyperbolic square. -/
theorem joint_reverse_square (r : ReturnsAt K e f o) (v w : V) (s : Rc) :
    let p := r.spine
    let C := ordered_compact p w
    let B := ordered_boost p v
    let x := (s,v)
    ordered_eq2 (C (C x)).2 (ordered_act p (neg p E) (B (B x))).2 ↔
      ordered_eq2 (ordered_scale p (ordered_h p v w) w) (ordered_scale p (ordered_h p v v) v) := by
  intro p C B x
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  obtain ⟨_,_,_,_,_,comm,unit,_⟩ := polar_code_laws r
  have neg_one (a : Rc) : eqc (mul p (neg p E) a) (neg p a) :=
    R.trans (polar_code_mul_neg r E a) (polar_code_opposite p (R.trans (comm E a) (unit a)))
  have step (a b : Rc) (h : eqc (neg p a) (neg p b)) : eqc a b :=
    R.trans (R.symm (polar_code_neg_neg r a))
      (R.trans (polar_code_opposite p h) (polar_code_neg_neg r b))
  let u := ordered_scale p (ordered_h p v w) w
  let t := ordered_scale p (ordered_h p v v) v
  have left : ordered_eq2 (C (C x)).2 (neg p u.1,neg p u.2) :=
    ⟨polar_code_mul_neg r _ _,polar_code_mul_neg r _ _⟩
  have right : ordered_eq2 (ordered_act p (neg p E) (B (B x))).2 (neg p t.1,neg p t.2) :=
    ⟨neg_one _,neg_one _⟩
  constructor
  · intro h
    have j := P.trans (P.symm left) (P.trans h right)
    exact ⟨step _ _ j.1,step _ _ j.2⟩
  intro h
  exact P.trans left (P.trans ⟨polar_code_opposite p h.1,polar_code_opposite p h.2⟩ (P.symm right))

/-- Opposite squares on the input v force the entire second direction
    onto the unit-scalar orbit of v, without a normalization of v. -/
theorem joint_square_orbit (r : ReturnsAt K e f o)
    {v : V} (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) (w : V) (s : Rc) :
    let p := r.spine
    let C := ordered_compact p w
    let B := ordered_boost p v
    let x := (s,v)
    ordered_eq2 (C (C x)).2 (ordered_act p (neg p E) (B (B x))).2 ↔
      ∃ a, eqc (mul p a (star p a)) E ∧ ordered_eq2 w (ordered_scale p a v) := by
  intro p C B x
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  let n := ordered_h p v v
  let m := ordered_h p v w
  have nz := joint_nonzero r live
  obtain ⟨_,_,_,_,assoc,comm,unit,_⟩ := polar_code_laws r
  have project {a : Rc} (av : ordered_eq2 w (ordered_scale p a v)) :
      ordered_eq2 (ordered_scale p m w) (ordered_scale p (mul p (mul p a (star p a)) n) v) := by
    have h := R.trans (ordered_h_congr p (P.refl v) av) (ordered_h_linear r a v v).2
    exact P.trans (ordered_scale_congr p (R.refl m) av) (P.trans (joint_factor r m a v)
      (ordered_scale_congr p (R.trans (polar_code_prod p (R.refl a) h)
        (R.symm (assoc a (star p a) n))) (P.refl v)))
  apply (joint_reverse_square r v w s).trans
  constructor
  · intro h
    have nonzero : ¬ eqc m (Z p) := by
      intro z
      have nil (u : V) : ordered_eq2 (ordered_scale p (Z p) u) (Z p,Z p) :=
        ⟨(joint_mul_zero p _).2,(joint_mul_zero p _).2⟩
      exact nz (joint_scale_pin r nz (P.trans (P.symm h)
        (P.trans (ordered_scale_congr p z (P.refl w)) (P.trans (nil w) (P.symm (nil v))))))
    obtain ⟨a,_,av⟩ := joint_ratio r nonzero h
    have val := joint_scale_pin r nz (P.trans (P.symm (project av)) h)
    exact ⟨a,joint_scalar_cancel p nz (R.trans val (R.symm (R.trans (comm E n) (unit n)))),av⟩
  rintro ⟨a,norm,av⟩
  exact P.trans (project av) (ordered_scale_congr p
    (R.trans (polar_code_prod p norm (R.refl n)) (R.trans (comm E n) (unit n))) (P.refl v))

/-- Orthogonality for the symmetric part of h, together with one
    opposite-square reading, is exactly the complex quarter turn.
    Hermitian orthogonality h(v,w)=0 would instead kill the reading. -/
theorem joint_orthogonal (r : ReturnsAt K e f o) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) (w : V) (s : Rc) :
    let p := r.spine
    let C := ordered_compact p w
    let B := ordered_boost p v
    let x := (s,v)
    (eqc (ordered_h p w v) (neg p (ordered_h p v w)) ∧
      ordered_eq2 (C (C x)).2 (ordered_act p (neg p E) (B (B x))).2) ↔
      ∃ a, ordered_phase p a ∧ ordered_eq2 w (ordered_scale p a v) := by
  intro p C B x
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  apply Iff.trans _ (joint_phase r live s)
  constructor
  · rintro ⟨orth,sq⟩
    obtain ⟨a,_,av⟩ := (joint_square_orbit r live w s).mp sq
    have val := R.trans (ordered_h_congr p av (P.refl v)) (ordered_h_linear r a v v).1
    exact ⟨P.trans (ordered_scale_congr p (R.refl _) av)
      (P.trans (joint_factor r _ a v) (ordered_scale_congr p (R.trans (R.symm val) orth) (P.refl v))),sq⟩
  rintro ⟨mix,sq⟩
  obtain ⟨a,an,av⟩ := joint_ratio r (joint_nonzero r live) mix
  exact ⟨R.trans (ordered_h_congr p av (P.refl v)) (R.trans (ordered_h_linear r a v v).1 an),sq⟩

/-- Once the two arrows at the base are fixed there is just one phase
    in scalar-code equality. The two signs belong to different pairs. -/
theorem joint_oriented (r : ReturnsAt K e f o) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) (w : V) (s : Rc) :
    let p := r.spine
    let C := ordered_compact p w
    let B := ordered_boost p v
    let x := (s,v)
    (eqc (ordered_h p w v) (neg p (ordered_h p v w)) ∧
      ordered_eq2 (C (C x)).2 (ordered_act p (neg p E) (B (B x))).2) ↔
      ∃ a, ordered_phase p a ∧
        (∀ b, ordered_eq2 w (ordered_scale p b v) ↔ eqc b a) ∧
        ordered_products p (ordered_scale p a) := by
  intro p C B x
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  apply (joint_orthogonal r live w s).trans
  constructor
  · rintro ⟨a,ph,av⟩
    refine ⟨a,ph,fun b => ⟨?_,?_⟩,ordered_words r ph (fun u => P.refl (ordered_scale p a u))⟩
    · exact fun bv => joint_scale_pin r (joint_nonzero r live) (P.trans (P.symm bv) av)
    exact fun ba => P.trans av (ordered_scale_congr p (R.symm ba) (P.refl v))
  rintro ⟨a,ph,uniq,_⟩
  exact ⟨a,ph,(uniq a).mpr (R.refl a)⟩

/-- A Hermitian-orthogonal second direction cannot reverse the square.
    The symmetric part vanishes while the scalar remains nonzero. -/
theorem joint_no_perp_square (r : ReturnsAt K e f o) {v w : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine))
    (perp : eqc (ordered_h r.spine v w) (Z r.spine)) (s : Rc) :
    let p := r.spine
    let C := ordered_compact p w
    let B := ordered_boost p v
    let x := (s,v)
    ¬ ordered_eq2 (C (C x)).2 (ordered_act p (neg p E) (B (B x))).2 := by
  intro p C B x sq
  have P := ordered_pair (Links K) e
  have nz := joint_nonzero r live
  have nil (u : V) : ordered_eq2 (ordered_scale p (Z p) u) (Z p,Z p) :=
    ⟨(joint_mul_zero p _).2,(joint_mul_zero p _).2⟩
  have h := (joint_reverse_square r v w s).mp sq
  exact nz (joint_scale_pin r nz (P.trans (P.symm h)
    (P.trans (ordered_scale_congr p perp (P.refl w)) (P.trans (nil w) (P.symm (nil v))))))

/-- On every returned table, both signs have nonzero generators.
    The same spatial axis reverses the square but fails orthogonality.
    The other coordinate axis does the reverse. -/
theorem joint_two_axes (r : ReturnsAt K e f o) :
    let p := r.spine
    let z := Z p
    let v := (E,z)
    let w := (z,E)
    let x := (z,v)
    let B := ordered_boost p v
    let C := ordered_compact p
    let orth := fun u => eqc (ordered_h p u v) (neg p (ordered_h p v u))
    let rev := fun u => ordered_eq2 (C u (C u x)).2 (ordered_act p (neg p E) (B (B x))).2
    (∀ c, let G := joint_generator p c v
      (¬ ordered_eq2 (G (E,z,z)).2 (z,z)) ∧ ∀ a b, joint_read p c a (G a) b (G b)) ∧
    (rev v ∧ ¬ orth v) ∧ (orth w ∧ ¬ rev w) := by
  intro p z v w x B C orth rev
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  obtain ⟨_,_,add0,_,_,_,_,_,_,_,_,_,nz,_⟩ := polar_code_laws r
  have live : ¬ ordered_eq2 v (z,z) := fun h => nz h.1
  have perp := R.trans ((ordered_mark r).2 w) (joint_zeros p).1
  have back : eqc (ordered_h p w v) z := R.trans
    (polar_code_sum p (joint_mul_zero p _).2
      (R.trans (polar_code_prod p (R.refl E) (joint_zeros p).1) (joint_mul_zero p E).1))
    (add0 z)
  refine ⟨fun c => ⟨fun a => live (P.trans (P.symm (joint_at_base r c v).2) a),
    joint_realize r c v⟩,⟨(joint_reverse_square r v v z).mpr (P.refl _),?_⟩,
    ⟨R.trans back (R.symm (R.trans (polar_code_opposite p perp) (joint_zeros p).2.1)),
      joint_no_perp_square r live perp z⟩⟩
  exact fun h => joint_nonzero r live (joint_no_double p h)

/-- This unmarked four-step symmetry of K supplies a working partner
    for *any* live boost. Conversely one partner already forces it. -/
theorem joint_orthogonal_cycle (r : ReturnsAt K e f o) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) (s : Rc) :
    let p := r.spine
    let B := ordered_boost p v
    let x := (s,v)
    ordered_cycle K ↔ ∃ w, let C := ordered_compact p w
      eqc (ordered_h p w v) (neg p (ordered_h p v w)) ∧
      ordered_eq2 (C (C x)).2 (ordered_act p (neg p E) (B (B x))).2 := by
  intro p B x
  apply ((ordered_cycle_iff r).trans (ordered_phase_iff r)).trans
  constructor
  · rintro ⟨a,ph⟩
    exact ⟨ordered_scale p a v,(joint_orthogonal r live _ s).mpr
      ⟨a,ph,(ordered_pair (Links K) e).refl _⟩⟩
  rintro ⟨w,hw⟩
  obtain ⟨a,ph,_⟩ := (joint_orthogonal r live w s).mp hw
  exact ⟨a,ph⟩

/-- An equivalent test for the history, with no quantifier over
    operator relations and no proposed complex direction as input. -/
theorem joint_orthogonal_history (r : ReturnsAt K e f o) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) (s : Rc) :
    let p := r.spine
    let B := ordered_boost p v
    let x := (s,v)
    script_sign_history K ↔
      (∃ w, let C := ordered_compact p w
        eqc (ordered_h p w v) (neg p (ordered_h p v w)) ∧
        ordered_eq2 (C (C x)).2 (ordered_act p (neg p E) (B (B x))).2) ∧
      ∀ y (N : Nat), ∃ k : Nat, N ≤ k ∧
        ∃ w, Temperature.Response K e f y (2^(k+1)+1) (2^(k+1)) w := by
  intro p B x
  exact (joint_pair_iff r).trans (and_congr
    ((joint_cycle r).symm.trans (joint_orthogonal_cycle r live s)) Iff.rfl)

/-- In the constructed real model, the two operators exist at every
    return. No nonzero direction succeeds with both tests, at any marks. -/
theorem joint_real_separation :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ Range.Unique K ∧ History.Continues K e f o ∧
      ∀ e f o (r : ReturnsAt K e f o),
        let p := r.spine
        let z := Z p
        let one := polar_code_one (Links K) e
        (∀ c, let G := joint_generator p c (one,z)
          (¬ ordered_eq2 (G (one,z,z)).2 (z,z)) ∧ ∀ a b, joint_read p c a (G a) b (G b)) ∧
        (∀ v, ¬ ordered_eq2 v (z,z) → ∀ s w, let x := (s,v)
          let B := ordered_boost p v
          let C := ordered_compact p w
          eqc (ordered_h p w v) (neg p (ordered_h p v w)) →
            ¬ ordered_eq2 (C (C x)).2 (ordered_act p (neg p one) (B (B x))).2) := by
  obtain ⟨law,_,_,_,_,_,_,cont,_,uniq,_,_,_,_,_,no,_⟩ :=
    Concise.FieldModel.ScriptCheck.real_history
  refine ⟨_,_,_,_,_,law,uniq,cont,?_⟩
  intro e f o r p z one
  refine ⟨(joint_two_axes r).1,?_⟩
  intro v live s w x B C orth sq
  have cycle := (joint_orthogonal_cycle r live s).mpr ⟨w,orth,sq⟩
  exact no ((Cycle.roots r).mpr ((ordered_cycle_iff r).mp cycle))

/-- A closed witness of simultaneous success with one global phase
    and all product orders, on a table carrying the required history. -/
theorem joint_complex_witness :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      script_sign_history K ∧ ¬ Repeat.Law K e f o ∧
      let p := r.spine
      ∃ a, ordered_phase p a ∧ ordered_products p (ordered_scale p a) ∧
        ∀ v, ¬ ordered_eq2 v (Z p,Z p) → ∀ s, let x := (s,v)
          let w := ordered_scale p a v
          let B := ordered_boost p v
          let C := ordered_compact p w
          eqc (ordered_h p w v) (neg p (ordered_h p v w)) ∧
          ordered_eq2 (C (C x)).2 (ordered_act p (neg p (polar_code_one (Links K) e)) (B (B x))).2 ∧
          (∀ y z, joint_read p false y (B y) z (B z) ∧ joint_read p true y (C y) z (C z)) ∧
          (∀ y, ordered_eq3 (C y) (ordered_act p a (B y))) := by
  obtain ⟨X,K,e,f,o,_,_,r,hist,miss⟩ := joint_exists
  have cycle := (joint_cycle r).mpr ((joint_pair_iff r).mp hist).1
  obtain ⟨a,ph⟩ := (ordered_phase_iff r).mp ((ordered_cycle_iff r).mp cycle)
  have P := ordered_pair (Links K) e
  refine ⟨X,K,e,f,o,r,hist,miss,a,ph,ordered_words r ph (fun u => P.refl _),?_⟩
  intro v live s x w B C
  obtain ⟨orth,sq⟩ := (joint_orthogonal r live w s).mpr ⟨a,ph,P.refl w⟩
  exact ⟨orth,sq,fun y z => ⟨joint_realize r false v y z,joint_realize r true w y z⟩,
    ordered_rotate r ph.1 (P.refl w)⟩

#print axioms joint_reverse_square
#print axioms joint_square_orbit
#print axioms joint_orthogonal
#print axioms joint_oriented
#print axioms joint_no_perp_square
#print axioms joint_two_axes
#print axioms joint_orthogonal_cycle
#print axioms joint_orthogonal_history
#print axioms joint_real_separation
#print axioms joint_complex_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
