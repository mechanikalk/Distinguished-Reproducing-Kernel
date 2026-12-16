import ReturnContactSignPair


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

local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq
local notation "Vec" => (Rc × Rc)
local notation "Vec3" => (Rc × Rc × Rc)
local notation "Zc" => polar_code_zero
local notation "Ec" => polar_code_one (Links K) e
local notation "ng" => polar_code_neg
local notation "Sc" => polar_code_carrier Q e
local notation "Wc" => (Sc × Sc × Sc)

/-- On any returning chart each type has a companion, whether or
    not a scalar quarter-turn exists. The displacement is the unit axis. -/
theorem ct_present (r : ReturnsAt K e f o) :
    let p := r.spine
    let z := Zc p
    let v := (Ec,z)
    ¬ ordered_eq2 v (z,z) ∧
      ∀ s : Bool, ∃ A : Vec3 → Vec3 → Prop, (∀ x, ∃ a, A x a) ∧
        ct_samples p A v s (!s) ∧ ct_samples p (fun x a => A (mi_reflect p x) a) v (!s) s ∧
        ∀ a b, A (z,v) a → A (mi_reflect p (z,v)) b → ¬ ordered_eq3 a b := by
  intro p z v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,nz,_⟩ := polar_code_laws r
  have live : ¬ ordered_eq2 v (z,z) := fun h => nz h.1
  refine ⟨live,?_⟩
  intro s
  let A := fun x a => a = joint_generator p s v x
  have total : ∀ x, ∃ a, A x a := fun _ => ⟨_,rfl⟩
  have T := ordered_triple (Links K) e
  have obs : ct_samples p A v s (!s) := by
    refine (ct_classify r total live s (!s)).mpr ⟨rfl,?_⟩
    rintro _ _ rfl
    exact T.refl _
  have dual := ct_reflect r total live obs
  have q := ((ct_classify r total live s (!s)).mp obs).2
  have d := ((ct_classify r (A := fun x a => A (mi_reflect p x) a)
    (fun x => total (mi_reflect p x)) live (!s) s).mp dual).2
  refine ⟨A,total,obs,dual,?_⟩
  intro a b ha hb eq
  have clash := (ct_identify r live s (!s)).mp (T.trans (T.symm (q _ _ ha))
    (T.trans eq (d _ _ hb)))
  cases s <;> cases clash

/-- Neither generator is labeled as compact or hyperbolic. All four
    signs are constrained together by the measured product trace. -/
theorem ct_trace (r : ReturnsAt K e f o) {A B : Vec3 → Vec3 → Prop}
    (ta : ∀ x, ∃ a, A x a) (tb : ∀ x, ∃ b, B x b)
    {v w : Vec} (lv : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    (lw : ¬ ordered_eq2 w (Zc r.spine,Zc r.spine)) {s t i j : Bool}
    (oa : ct_samples r.spine A v s t) (ob : ct_samples r.spine B w i j)
    (read : joint_trace r.spine A B) :
    t = !s ∧ i=t ∧ j=s ∧ ∃ a, ordered_phase r.spine a ∧
      ordered_eq2 w (ordered_scale r.spine a v) := by
  obtain ⟨st,fA⟩ := (ct_classify r ta lv s t).mp oa
  obtain ⟨ij,fB⟩ := (ct_classify r tb lw i j).mp ob
  let p := r.spine
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  have T := ordered_triple (Links K) e
  have move (k : Bool) (u : Vec) {x y : Vec3} (h : ordered_eq3 x y) :
      ordered_eq3 (joint_generator p k u x) (joint_generator p k u y) := by
    cases k
    · exact ordered_B_congr p u h
    exact ordered_C_congr p (P.refl u) h
  obtain ⟨_,_,_,_,_,_,_,bq,_,qa,qb,al,bs,bt,aj,mix,sq⟩ := read
  have base := T.trans (fA _ _ bq) (joint_at_base r s v)
  have a := T.trans (fA _ _ qa) (move s v base)
  have b := T.trans (fB _ _ qb) (move i w base)
  have l := T.trans (fB _ _ al) (move i w a)
  have m := T.trans (fA _ _ bs) (move s v b)
  have u := T.trans (fB _ _ bt) (move i w b)
  have n := T.trans (fA _ _ aj) (move s v a)
  obtain ⟨h,ph⟩ := ct_products r (w := w) lv s i
    (P.trans (P.symm l.2) (P.trans mix m.2))
    (P.trans (P.symm u.2) (P.trans sq (ordered_scale_congr p (R.refl _) n.2)))
  subst i
  subst j
  refine ⟨st,st.symm,?_,ph⟩
  cases s <;> rfl

/-- The existing cycle is exactly the existence of two live responses
    with independent sign choices satisfying the joint product trace. -/
theorem ct_cycle (r : ReturnsAt K e f o) :
    let p := r.spine
    let z := Zc p
    ordered_cycle K ↔ ∃ (A B : Vec3 → Vec3 → Prop) (v w : Vec) (s t i j : Bool),
      (∀ x, ∃ a, A x a) ∧ (∀ x, ∃ b, B x b) ∧
      ¬ ordered_eq2 v (z,z) ∧ ¬ ordered_eq2 w (z,z) ∧
      ct_samples p A v s t ∧ ct_samples p B w i j ∧ joint_trace p A B := by
  intro p z
  have eq := (ordered_cycle_iff r).trans (ordered_phase_iff r)
  constructor
  · intro cycle
    obtain ⟨a,ph⟩ := eq.mp cycle
    let v := (Ec,z)
    let w := ordered_scale p a v
    have lv := (ct_present r).1
    obtain ⟨_,_,_,_,_,_,unit,_⟩ := polar_code_laws r
    have R := polar_code_equivalence (Links K) e
    have T := ordered_triple (Links K) e
    have lw : ¬ ordered_eq2 w (z,z) :=
      fun h => ordered_phase_nonzero r ph (R.trans (R.symm (unit a)) h.1)
    let A := fun x y => y = ordered_boost p v x
    let B := fun x y => y = ordered_compact p w x
    have ta : ∀ x, ∃ y, A x y := fun _ => ⟨_,rfl⟩
    have tb : ∀ x, ∃ y, B x y := fun _ => ⟨_,rfl⟩
    refine ⟨A,B,v,w,false,true,true,false,ta,tb,lv,lw,
      (ct_classify r ta lv false true).mpr ⟨rfl,?_⟩,
      (ct_classify r tb lw true false).mpr ⟨rfl,?_⟩,joint_trace_build r lv ph⟩
    · rintro _ _ rfl
      exact T.refl _
    rintro _ _ rfl
    exact T.refl _
  rintro ⟨_,_,_,_,_,_,_,_,ta,tb,lv,lw,oa,ob,read⟩
  obtain ⟨_,_,_,a,ph,_⟩ := ct_trace r ta tb lv lw oa ob read
  exact eq.mpr ⟨a,ph⟩

#print axioms ct_present
#print axioms ct_trace
#print axioms ct_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

