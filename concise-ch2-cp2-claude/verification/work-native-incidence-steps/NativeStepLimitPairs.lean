import NativeReplaySolution

/-! Sparse adjacent samples are enough to exclude a positive cycle of
the numeral diagram. A cycle would make every binary sequence rapid.
Every retained pair of an alternating sequence still sees both values.
No ordering arithmetic on the indices is needed for this argument. -/
set_option genInjectivity false
set_option maxHeartbeats 2100000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Numeral Radial Conjugate Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o : X}

/-- Both members of each retained pair must pass the same eventual
tolerance test. The retained indices may have arbitrarily large gaps. -/
def PairCluster (Q : X → X → Prop) (e f i : X) (a : Nat → X) :=
  ∃ (φ : Nat → Nat) (z : X), (∀ n, PointNatLE Q e f n (φ n)) ∧
    ∀ c, PointPositive Q e f c → ∃ m, ∀ n, PointNatLE Q e f m n →
      (a (φ n)=z ∨ PointWithin Q e f i (a (φ n)) z c) ∧
      (a (φ n).succ=z ∨ PointWithin Q e f i (a (φ n).succ) z c)

structure ClusterTests (Q : X → X → Prop) (e f i : X) : Prop where
  thin : ∀ {a}, PointRapid Q e f i a → PairCluster Q e f i a
  plus : PointGraph Q e f i (Plus Q e f)
  times : PointGraph Q e f i (Times Q e f)
  conjugate : ∀ {a b x y}, PointRapidTo Q e f i a x → PointRapidTo Q e f i b y →
    (∀ n, Conjugate Q e f (a n) (b n)) → Conjugate Q e f x y
  hit : ∀ x y, Radial Q e x → Radial Q e y → Q x y →
    PointReached Q e f i x ∨ PointReached Q e f i y

theorem PointGround.clusters (h : PointGround Q e f i) : ClusterTests Q e f i := by
  have g := h.limits
  have k := h.code_arithmetic
  refine ⟨?_,g.plus,g.times,g.conjugate,g.hit⟩
  intro a ha
  obtain ⟨z,hz⟩ := g.finish ha
  refine ⟨id,z,fun n => (k.le _ _).mpr (Nat.le_refl n),fun c hc => ?_⟩
  obtain ⟨m,hm⟩ := hz c hc
  exact ⟨m,fun n hn => ⟨hm n hn,hm _ ((k.le _ _).mpr (Nat.le_succ_of_le ((k.le _ _).mp hn)))⟩⟩

namespace ClusterTests

private def phase : Nat → Bool
  | .zero => true
  | .succ n => !(phase n)

private def pulse (o e : X) (n : Nat) := if phase n then o else e

/-- Clearing a vanishing denominator identifies the zero and unit
readings. The tolerance check also vanishes, with a positive gap
witnessed by the same cycle. -/
theorem cycle_rapid (p : LeanPencils Q e f) (d : LeanDrawings Q e f i)
    (u : UnitSteps Q e f) {n : Nat} (hn : Numeral Q e f n.succ o) (ho : Origin Q o)
    (a : Nat → X) (ha : ∀ m, a m=o ∨ a m=e) : PointRapid Q e f i a := by
  let c : GaussianCode := ⟨0,0,n⟩
  have hl : LiteralPoint Q e f o := ⟨0,ho⟩
  have plus := ((u.plus_zero _ _ hl ho).1 _).mpr rfl
  have mul := (u.times_zero _ _ hl ho o).mpr rfl
  have unit := (u.times_zero _ _ ⟨1,u.first ho d⟩ ho o).mpr rfl
  have vanish (x : X) (hx : Drawn Q e f i x) : Times Q e f o x o := by
    obtain ⟨_,z,_,hz,_⟩ := plus
    obtain ⟨_,_,_,_,hg,_⟩ := d.sum e x ⟨.one,rfl⟩ hx
    obtain rfl := p.strip o o z ho hz
    exact ⟨_,_,hz,hg,.inr (fun ⟨w,_,hw⟩ => ho _ hw)⟩
  have denominator (k : Nat) (y : X) (hy : Numeral Q e f k.succ y) :
      IntegerTerm.Draw Q e f (.add (.nat k) .one) y := by
    obtain ⟨x,hx,hp⟩ := hy
    exact ⟨x,hx,e,rfl,hp⟩
  have hd := denominator n o hn
  have hzero : IntegerTerm.Draw Q e f (.mul (.lit 0) .one) o :=
    ⟨o,ho,e,rfl,vanish _ ⟨.one,rfl⟩⟩
  have hh : IntegerTerm.Equal Q e f (.mul (.lit 0) .one) (.mul (.nat 0) (PointCode.den c)) :=
    ⟨o,hzero,o,ho,o,hd,mul⟩
  refine ⟨fun _ => c,fun m => ?_,fun m _ _ _ _ => ?_⟩
  · rcases ha m with h|h
    · exact ⟨.zero,⟨hh,hh⟩,h.symm ▸ ho⟩
    · exact ⟨.one,⟨⟨o,hzero,e,rfl,o,hd,unit⟩,hh⟩,h⟩
  · let t : IntegerTerm := .mul (.lit 0) (IntegerTerm.denominator c)
    have ht : IntegerTerm.Draw Q e f t o := ⟨o,ho,o,hd,mul⟩
    have hx : IntegerTerm.Draw Q e f (.sub t t) o := ⟨o,ht,o,ht,plus⟩
    have hs : IntegerTerm.Draw Q e f (.mul (.sub t t) (.sub t t)) o := ⟨o,hx,o,hx,mul⟩
    have hq : IntegerTerm.Draw Q e f (.mul (PointCode.den c) (PointCode.den c)) o :=
      ⟨o,hd,o,hd,mul⟩
    obtain ⟨y,hy⟩ := u.draw (Int.ofNat m.succ)
    have hdraw (k : Nat) (z : X) (hz : Numeral Q e f k z) : Drawn Q e f i z := by
      induction k generalizing z with
      | zero => exact ⟨.zero,hz⟩
      | succ k ih =>
        obtain ⟨v,hv,hp⟩ := hz
        obtain ⟨t,ht⟩ := ih v hv
        exact ⟨.add t .one,v,ht,e,rfl,hp⟩
    exact ⟨o,⟨o,⟨o,hs,o,hs,plus⟩,y,denominator _ _ hy,vanish y (hdraw m.succ _ hy)⟩,
      o,⟨o,hq,o,hq,mul⟩,n,o,hn,plus⟩

theorem apart (h : ClusterTests Q e f i) (p : LeanPencils Q e f)
    (d : LeanDrawings Q e f i) (u : UnitSteps Q e f) :
    ∀ (n : Nat) x, Numeral Q e f n.succ x → ¬ Origin Q x := by
  intro n o hn ho
  obtain ⟨φ,z,_,hz⟩ := h.thin (cycle_rapid p d u hn ho (pulse o e)
    (fun m => by unfold pulse; split; exact .inl rfl; exact .inr rfl))
  have common (x : X) (hx : x=o ∨ x=e) (hs : Conjugate Q e f x x) : Conjugate Q e f x z := by
    have hr := cycle_rapid p d u hn ho (fun _ => x) (fun _ => hx)
    have ht : PointTends Q e f i (fun _ => x) z := by
      intro c hc
      obtain ⟨m,hm⟩ := hz c hc
      obtain ⟨y,hy⟩ := u.draw (Int.ofNat m)
      obtain ⟨a,b⟩ := hm m ⟨y,hy,y,hy,.inl rfl⟩
      have hit : x=pulse o e (φ m) ∨ x=pulse o e (φ m).succ := by
        unfold pulse
        rw [phase]
        cases phase (φ m) with
        | true => exact hx
        | false => exact hx.symm
      exact ⟨m,fun _ _ => hit.elim (fun he => he.symm ▸ a) (fun he => he.symm ▸ b)⟩
    exact h.conjugate ⟨hr,fun _ _ => ⟨0,fun _ _ => .inl rfl⟩⟩ ⟨hr,ht⟩ (fun _ => hs)
  have s₀ := common o (.inl rfl) (d.fixZero _ ho)
  have s₁ := common e (.inr rfl) d.fixOne
  obtain ⟨_,_,_,_,hg,_⟩ := d.sum e o ⟨.one,rfl⟩ ⟨.zero,ho⟩
  exact d.unit ((p.strip_eq (p.same_star s₀ s₁) s₀.1 ho hg).symm ▸ ho)

theorem integers (h : ClusterTests Q e f i) (p : LeanPencils Q e f) (d : LeanDrawings Q e f i)
    (u : UnitSteps Q e f) : IntegerSteps Q e f :=
  ⟨u.draw,h.apart p d u,u.plus_zero,u.plus_step,u.times_zero,u.times_step⟩

end ClusterTests

#print axioms PairCluster
#print axioms ClusterTests
#print axioms PointGround.clusters
#print axioms ClusterTests.cycle_rapid
#print axioms ClusterTests.apart
#print axioms ClusterTests.integers
end Concise.NativeIncidenceDiagram
