import HistoryExact
import HistorySplit
import HistoryNormal


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

variable {S : X → Prop} {R : X → X → Prop} {n : Nat}

theorem positive_mass (law : ReturnsAt K e f o)
    (s : Mass (Links K) e f (fun x w => Weight K e f x i w) S z) (inh : ∃ x, S x) :
    SquareValue (Links K) e f z ∧ ¬ Origin (Links K) z := by
  obtain ⟨p,anc,_⟩ := geometry law
  have op := Seed.moves p.incidence p.moves
  have go (n : Nat) (a : X) (sa : PartialSum (Links K) e f (fun x w => Weight K e f x i w) S n a) :
      SquareValue (Links K) e f a ∧ (Origin (Links K) a → ∀ j, j ≤ n →
        ∀ x, Numeral (Links K) e f j x → ¬ S x) := by
    induction n generalizing a with
    | zero =>
      obtain ⟨x,hx,h⟩ := sa
      rcases h with ⟨_,wa⟩|⟨ns,oa⟩
      · obtain ⟨sw,nw⟩ := Temperature.positive law wa
        exact ⟨sw,fun hz => (nw hz).elim⟩
      refine ⟨nonnegative p anc (Mark.zero oa),?_⟩
      intro _ j hj y hy sy
      obtain rfl := Nat.eq_zero_of_le_zero hj
      exact ns (((p.pin hy).trans (p.pin hx).symm) ▸ sy)
    | succ n ih =>
      obtain ⟨x,hx,h⟩ := sa
      rcases h with ⟨_,b,w,sb,rw,add⟩|⟨ns,prev⟩
      · obtain ⟨sw,nw⟩ := Temperature.positive law rw
        have sq := (ih b sb).1
        have nz := norm_sum_live p sw sq nw (op.commute p.origin add)
        exact ⟨square_sum p anc sq sw add,fun hz => (nz hz).elim⟩
      obtain ⟨sq,loss⟩ := ih a prev
      refine ⟨sq,?_⟩
      intro hz j hj y hy sy
      rcases Nat.eq_or_lt_of_le hj with eq|lt
      · subst j
        obtain ⟨_,_,_,only⟩ := index_value p (n+1)
        exact ns (((only _ hy).trans (only _ hx).symm) ▸ sy)
      exact loss hz j (Nat.le_of_succ_le_succ lt) y hy sy
  obtain ⟨n,cn,sn⟩ := s
  obtain ⟨x,sx⟩ := inh
  obtain ⟨j,hj,num⟩ := cn x sx
  obtain ⟨sq,loss⟩ := go n z sn
  exact ⟨sq,fun hz => loss hz j hj x num sx⟩

theorem stage_mass (law : ReturnsAt K e f o) (hi : 1 ≤ i)
    (two : Plus (Links K) e f e e t) (n : Nat) :
    ∃ z, Mass (Links K) e f (fun x w => Weight K e f x i w) (Growth.Stage K n) z ∧
      (∀ a, Mass (Links K) e f (fun x w => Weight K e f x i w) (Growth.Stage K n) a → a=z) ∧
      NormBelow (Links K) e f e z ∧ NormLess (Links K) e z t := by
  obtain ⟨z,s,only⟩ := mass_exists law i (fun _ => stage_test law n) (stage_cover law n)
  exact ⟨z,s,only,total_bound law hi (retained law n) two s⟩

theorem added (law : ReturnsAt K e f o) (i n j : Nat) :
    ∃ z, Mass (Links K) e f (fun x w => Weight K e f x i w)
      (fun x => Growth.Stage K j x ∧ ¬ Growth.Stage K n x) z := by
  obtain ⟨m,mc⟩ := stage_cover law j
  have test (x : X) (rx : Radial (Links K) e x) :
      (Growth.Stage K j x ∧ ¬ Growth.Stage K n x) ∨ ¬ (Growth.Stage K j x ∧ ¬ Growth.Stage K n x) := by
    rcases stage_test law n rx with old|new
    · exact .inr (fun h => h.2 old)
    rcases stage_test law j rx with yes|no
    · exact .inl ⟨yes,new⟩
    exact .inr (fun h => no h.1)
  obtain ⟨z,s,_⟩ := mass_exists law i test ⟨m,fun x h => mc x h.1⟩
  exact ⟨z,s⟩

/-- Strict increase and a uniform upper bound on the total increase
    through every later finite stage. All sums use the same reading. -/
theorem remaining (law : ReturnsAt K e f o) (hi : 1 ≤ i) (lt : n < j)
    (old : Mass (Links K) e f (fun x w => Weight K e f x i w) (Growth.Stage K n) a)
    (next : Mass (Links K) e f (fun x w => Weight K e f x i w) (Growth.Stage K j) c) :
    NormLess (Links K) e a c ∧ ∃ b m t, Plus (Links K) e f a b c ∧
      Numeral (Links K) e f (n+1) m ∧ Times (Links K) e f m t e ∧ NormLess (Links K) e b t := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨b,s⟩ := added law i n j
  obtain ⟨_,d,_,_,_,fresh,_⟩ := exact_scale law n
  obtain ⟨sb,nb⟩ := positive_mass law s ⟨d,Growth.later lt fresh.1,fresh.2⟩
  have add := split_later law (Nat.le_of_lt lt) old s next
  obtain ⟨m,t,num,inv,_⟩ := inverse_mark p anc ab n
  exact ⟨⟨(norm_test p anc _ _).mpr ⟨b,sb,add⟩,(norm_strict p add).mpr nb⟩,
    b,m,t,add,num,inv,tail_bound law (weight_budget law hi) num inv s⟩

theorem bounded_history (law : ReturnsAt K e f o) (hi : 1 ≤ i) (n : Nat) :
    ∃ t z, Plus (Links K) e f e e t ∧
      Mass (Links K) e f (fun x w => Weight K e f x i w) (Growth.Stage K n) z ∧
      NormBelow (Links K) e f e z ∧ NormLess (Links K) e z t ∧
      ∀ x, Growth.Stage K n x → ∃ w a v, Weight K e f x i w ∧
        Times (Links K) e f z a w ∧ Times (Links K) e f t a v ∧ NormLess (Links K) e w v := by
  have p := (geometry law).1
  obtain ⟨t,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (a:=e) (b:=e) (.inl rfl) (.inl rfl)
  obtain ⟨z,s,_,lo,hi'⟩ := stage_mass law hi two n
  refine ⟨t,z,two,s,lo,hi',?_⟩
  intro x _
  obtain ⟨w,wt,_⟩ := weight law x i
  obtain ⟨a,za,_,_,_,v,ta,wv⟩ := normalize law two lo hi' wt
  exact ⟨w,a,v,wt,za,ta,wv⟩

#print axioms positive_mass
#print axioms stage_mass
#print axioms added
#print axioms remaining
#print axioms bounded_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
