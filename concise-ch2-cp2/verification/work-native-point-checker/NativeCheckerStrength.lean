import NativeCheckerReplay
import NativeCheckerSound

/-! Strengthen every finite certificate with the behavior of the
point checker. The comparison with the former interpretation is
pointwise and holds before assuming any solution. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.PointCheck
open NativeIncidencePlane (Origin Radial Plus Numeral Both EitherBit)
open NativeClosureProof (Table Rule Question Proof)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z : X}

open NativeClosureProof (Interpretation Holds Entails)

structure Verified (Q : X → X → Prop) (e f : X) (T : Table) : Prop where
  gates : GateRead Q e f
  preservation : ∀ U us vs ks, Accept Q e f U us vs ks → ∀ V : X → Prop,
    (∀ r, r ∈ U → (∀ x, x ∈ r.1 → V x) → V r.2) →
    (∀ x, x ∈ us → V x) → ∀ y, y ∈ vs → V y
  programExists : ∃ U, Encoded Q e f T U
  codeExists : ∀ xs, ∃ us, Coded Q e f xs us
  keysUnique : ∀ U us vs ks, Accept Q e f U us vs ks →
    ∃ p, Coded Q e f p ks ∧ ∀ q, Coded Q e f q ks → q=p
  compare : ∀ U xs ys us vs, Encoded Q e f T U → Coded Q e f xs us → Coded Q e f ys vs →
    (∀ p ks, Coded Q e f p ks → (Accept Q e f U us vs ks ↔ LocalCheck.check T (xs,ys) p=true)) ∧
    ((∃ ks, Accept Q e f U us vs ks) ↔ Entails T (xs,ys)) ∧
    ((∃ ks, Accept Q e f U us vs ks) ↔ Forced Q e f (Formula.consequence T (xs,ys)))

theorem verified (h : Three Q e f i) (T : Table) : Verified Q e f T := by
  refine ⟨gate_read h,fun _ _ _ _ => sound h,program h T,code h,?_,?_⟩
  · intro _ _ _ _ success
    obtain ⟨p,a⟩ := keys success
    exact ⟨p,a,fun _ b => unique_code h b a⟩
  · intro _ _ _ _ _ enc a b
    exact ⟨fun _ _ => accepts_iff h enc a b,complete h enc a b,on_points h enc a b⟩

def strengthened (Q : X → X → Prop) (e f i : X) : Interpretation := fun j =>
  unionMeaning Q e f i j ∧
  ∀ n, j=(levels Q e f i n).count → Verified Q e f (levels Q e f i n).table

theorem agree (j : Nat) : strengthened Q e f i j ↔ unionMeaning Q e f i j := by
  refine ⟨And.left,fun g => ⟨g,?_⟩⟩
  intro n eq
  exact verified ((union_certificate n).mp (eq ▸ g)).original _

theorem assertion (n : Nat) :
    let s := levels Q e f i n
    strengthened Q e f i s.count ↔ s.assertion Q e f i ∧ Verified Q e f s.table := by
  exact ⟨fun p => ⟨(union_certificate n).mp p.1,p.2 n rfl⟩,
    fun p => (agree _).mpr ((union_certificate n).mpr p.1)⟩

theorem move_support {V W : Interpretation} (g : ∀ j, V j ↔ W j)
    (u : InfiniteEquation V) : InfiniteEquation W := by
  intro j
  constructor
  · intro w
    obtain ⟨r,hr,eq,holds⟩ := (u j).mp ((g j).mpr w)
    exact ⟨r,hr,eq,fun k hk => (g k).mp (holds k hk)⟩
  · rintro ⟨r,hr,eq,holds⟩
    exact (g j).mp ((u j).mpr ⟨r,hr,eq,fun k hk => (g k).mpr (holds k hk)⟩)

theorem same_solutions :
    InfiniteEquation (strengthened Q e f i) ↔ InfiniteEquation (unionMeaning Q e f i) :=
  ⟨move_support agree,move_support fun j => (agree j).symm⟩

theorem geometric_iff :
    InfiniteEquation (strengthened Q e f i) ↔ Pressure Q e f i :=
  same_solutions.trans geometric_fixed_iff

#print axioms Verified
#print axioms verified
#print axioms agree
#print axioms assertion
#print axioms move_support
#print axioms same_solutions
#print axioms geometric_iff
end Concise.NativeIncidenceDiagram.LocalBook.PointCheck
