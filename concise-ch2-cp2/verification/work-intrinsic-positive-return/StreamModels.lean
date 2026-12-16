import StreamSelection
import StreamDichotomy
import StreamSigns

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionLimit
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance
variable {r s f g j l₁ l₂ : Nat → F}

open CycleForms PhaseGrowth

/-- Every separate reading is thermally visible. No scale persists
    for this sequence, even if one asks only for arbitrarily late hits. -/
theorem changing_scale (join : JointTail f g) (sk : ∀ n, (f n)† = -(f n))
    (prod : ∀ n, f n*g n = -𝟙) (gap : ∀ n, f n≠g n) :
    let K := Entries (compactPoint (F:=F))
    let P := fun i => negPoint (sm (f i) pe) (sm (f i) pe)
    (∀ i, ∃ m, History.Visible K pe pf m (P i)) ∧
    (∀ m, ∃ r : Nat, ∀ i, r ≤ i → ¬ History.Visible K pe pf m (P i)) := by
  intro K P
  refine ⟨fun i => ⟨_,visible_self _⟩,?_⟩
  intro m
  obtain ⟨r,test⟩ := thermal_pole join sk prod m
  exact ⟨r,fun i hi h => gap i ((test i hi).mp h).1⟩

/-- The growing model realizes a common turn in the tail relation.
    No original scalar represents this turn. The crossed table returns
    exactly while the single-map pole escapes every fixed scale. -/
theorem growth_without_descent :
    ∃ (D : Type) (_ : Fld D),
      let K := Entries (compactPoint (F:=D))
      Range.Unique K ∧ Reproducing D ∧ Release.Expands K K ∧ History.Continues K pe pf po ∧
      (¬ Replies (𝟙 : D)) ∧
      ∃ A B : Nat → D,
        JointTail A B ∧ JointTail (fun n => A n*A n) (fun _ => -𝟙) ∧
        (∀ a, ¬ JointTail A (fun _ => a)) ∧
        (∀ n v w, compactPoint (sm (A n) v) (sm (B n) w) = compactPoint v w ∧
          negPoint (sm (A n) v) (sm (B n) w) = negPoint v w) ∧
        (∀ i, ∃ m, History.Visible K pe pf m (negPoint (sm (A i) pe) (sm (A i) pe))) ∧
        (∀ m, ∃ r : Nat, ∀ i, r ≤ i → ¬ History.Visible K pe pf m
          (negPoint (sm (A i) pe) (sm (A i) pe))) := by
  obtain ⟨D,inst,sep,uniq,_,grow,cont,_,_,no⟩ := approximation_without_phase
  obtain ⟨H,pos,avg,_⟩ := sep.2.2.2.2.1
  have rep : Reproducing D := ⟨H,pos,avg⟩
  obtain ⟨A,B,h,each,sq,_⟩ := transport_columns uniq rep
  have prod := fun n => (each n).2.2.1
  have gap : ∀ n, A n≠B n := fun n eq => sep.2.2.2.1 _ ((paired_equal (prod n)).mpr eq)
  exact ⟨D,inst,uniq,rep,grow,cont,no,A,B,h,sq,
    fun a hit => sep.2.2.2.1 a (tail_const_product hit sq),fun n => (each n).2.2.2.1,
    changing_scale h (fun n => (each n).1) prod gap⟩

theorem amplify_phase {v : Pt F} (sq : k*k = -𝟙) (hp : Cone p)
    (bal : (compactPoint v v).1*(p*p)=𝟙) :
    ∃ a : F, a† = -a ∧ a*a† = (compactPoint v v).1 := by
  let d := (compactPoint v v).1
  have sk := forced_skew sq
  have fd : d†=d := cone_fixed (diag_order v).1
  have fp := cone_fixed hp
  refine ⟨k*(d*p),by rw [cjM,cjM,sk,fd,fp,neg_mul],?_⟩
  rw [cjM,cjM,sk,fd,fp]
  calc
    _ = -(k*k)*(d*(d*(p*p))) := by fring
    _ = d := by rw [sq,neg_neg,one_mul,show d*(p*p)=𝟙 from bal,mul1]

/-- Even in the ordered complex model a particular nonstationary
    approach can miss the pole at every finite stage. Evaluating the
    actual limiting scalar and evaluating along the approach differ. -/
theorem descent_without_pole_continuity :
    let D := Euclid.Complex
    let K := Entries (compactPoint (F:=D))
    ∃ (A B : Nat → D) (a : D),
      JointTail A B ∧ JointTail A (fun _ => a) ∧ a*a = -𝟙 ∧
      negPoint (sm a pe) (sm a pe) = po ∧
      (∀ n, negPoint (sm (A n) pe) (sm (B n) pe) = po) ∧
      (¬ JointTail (fun n => (negPoint (sm (A n) pe) (sm (A n) pe)).1)
        (fun n => (negPoint (sm (A n) pe) (sm (A n) pe)).1)) ∧
      (∀ m, ∃ r : Nat, ∀ i, r ≤ i → ¬ History.Visible K pe pf m
        (negPoint (sm (A i) pe) (sm (A i) pe))) := by
  intro D K
  obtain ⟨uniq,_,_,all⟩ := all_columns
  obtain ⟨i,sq,sk,_⟩ := Euclid.phase
  obtain ⟨p,fit,_⟩ := all pe
  obtain ⟨hp,bal⟩ := (chart_meet uniq pe p).mp fit
  obtain ⟨k,hk,norm⟩ := amplify_phase (v:=pe) sq hp bal
  obtain ⟨join,each,square⟩ := skew_columns uniq hk norm
  have neg := fun n => (each n).1
  have prod := fun n => (each n).2.2
  have gap := strict_skew (mark_nontrivial D) norm
  obtain ⟨a,hit⟩ := (phase_descends uniq norm).mpr ⟨p,fit⟩
  have h := tail_const_product hit square
  refine ⟨_,_,a,join,hit,h,exact_pole (forced_skew h) h,?_,
    (pole_escape join neg prod gap).2,(changing_scale join neg prod gap).2⟩
  intro n
  have base : negPoint (pe : Pt D) pe = po :=
    (paired_tables sk sq pe pe).2.symm.trans (exact_pole sk sq)
  exact (paired_tables (each n).2.1 (prod n) pe pe).2.trans base

#print axioms changing_scale
#print axioms growth_without_descent
#print axioms amplify_phase
#print axioms descent_without_pole_continuity
end Concise.FieldModel.SectionLimit
