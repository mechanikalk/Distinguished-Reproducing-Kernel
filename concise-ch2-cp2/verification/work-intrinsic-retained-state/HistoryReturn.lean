import HistoryTotal
import HistoryLag
import HistoryCooling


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

/-- Joint conclusions about the origin-generated history.
    The threshold test and the distinct-label sum are evaluated on the same
    tables. Neither test is used as an admissibility condition. -/
def Continues (K : X → X → X → Prop) (e f o : X) :=
  (∀ L, FullReply K L → Expands K L) ∧
  (∀ i j, Decays K e f i j ↔ j < i) ∧
  (∃ t, ScaleAt K e f 2 1 t ∧ Decays K e f 2 1 ∧ ¬ Origin (Links K) t) ∧
  (∀ m, Mark (Links K) e m → ∃ n, ∀ j, n ≤ j → ∀ L, FullReply K L →
    ∀ x y z, Visible K e f m x → Visible K e f m y → Visible K e f m z →
      (Growth.Seen L (Growth.Stage K j) x y z ↔ Growth.Seen K (Growth.Stage K n) x y z)) ∧
  (∀ n, 1 ≤ n → ∃ x d h, Growth.Stage K n x ∧ K x x d ∧ Layer K n d ∧ K d d h ∧ Layer K (n+1) h ∧
    (∀ m, Growth.Stage K (n+1) m → ∀ (i j : Nat) (w u : X), 1 ≤ j → Decays K e f i j →
      Temperature.Response K e f x i j w → Times (Links K) e f m w u →
      ¬ NormBelow (Links K) e f e u) ∧
    ∀ y, Growth.Stage K n y → ∃ w u, Weight K e f y 2 w ∧
      Times (Links K) e f h w u ∧ NormBelow (Links K) e f e u) ∧
  (∀ n, 1 ≤ n → Growth.Stage K n e ∧ ∃ z w a m v,
      Mass (Links K) e f (fun x w => Weight K e f x 2 w) (Growth.Stage K n) z ∧
      Weight K e f e 2 w ∧ Times (Links K) e f z a w ∧ Numeral (Links K) e f 128 m ∧
      Times (Links K) e f m a v ∧ NormLess (Links K) e e v) ∧
  K o o e ∧ (¬ Vanishes K e f o) ∧ Vanishes K e f e ∧
  (¬ ∃ S : X → Prop, (∃ x, S x) ∧ (∀ x, S x → ¬ Vanishes K e f x) ∧
    ∀ x y, S x → (∀ L, FullReply K L → L x x y) → S y)

theorem persistence (law : ReturnsAt K e f o) : Continues K e f o := by
  have p := (geometry law).1
  have h1 := Nat.le_refl 1
  have h2 : 1 ≤ 2 := Nat.le.step h1
  obtain ⟨t,_,atT,_,nt,_⟩ := scale law h2 h1
  have whole := comparison_one.mpr ⟨e,f,o,law⟩
  refine ⟨fun _ reply => Release.expands whole (MatchesAll.same (datum_full law.datum) reply),
    fun _ _ => sharp law,⟨t,atT,(sharp law).mpr (Nat.le_refl 2),nt⟩,?_,?_,?_,law.1.1 o,
    origin_retained law,emitted law (law.1.1 o),Temperature.incompatible law⟩
  · intro m mk
    obtain ⟨n,_,same⟩ := stationary law mk
    exact ⟨n,same⟩
  · intro n hn
    obtain ⟨x,d,h,_,sx,row,fd,kh,fh,_,no,iff',le⟩ := two_steps law hn
    exact ⟨x,d,h,sx,row,fd,kh,fh,no,(iff' h).mpr le⟩
  intro n hn
  have se : Growth.Stage K 1 e := .inr ⟨o,o,p.origin,p.origin,law.1.1 o⟩
  obtain ⟨_,z,two,s,lo,hi,_⟩ := bounded_history law h2 n
  obtain ⟨w,a,m,v,wt,za,num,ma,ev⟩ := calibration law two lo hi
  exact ⟨Growth.later hn se,z,w,a,m,v,s,wt,za,num,ma,ev⟩

theorem joint (whole : WholeComparison K) : ∃ e f o, ReturnsAt K e f o ∧ Continues K e f o := by
  obtain ⟨e,f,o,law⟩ := comparison_one.mp whole
  exact ⟨e,f,o,law,persistence law⟩

#print axioms Continues
#print axioms persistence
#print axioms joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
