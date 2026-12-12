import NativeReplayPointTests
import NativeReplaySteps

/-! The point tests exclude a positive cycle of the numeral graph.
If such a cycle existed, one code would represent both zero and one.
An alternating sequence would pass the point test for rapid convergence.
Its limit would provide a common conjugate and collapse the unit. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Plus Numeral Times Conjugate)
variable {X : Type} {Q : X → X → Prop} {e f i o : X}

structure UnitSteps (Q : X → X → Prop) (e f : X) : Prop where
  draw : ∀ a, ∃ x, IntegerReading Q e f a x
  plus_zero : ∀ x o, LiteralPoint Q e f x → Origin Q o → StepSum Q e f x o x
  plus_step : ∀ x y u z v, LiteralPoint Q e f x → LiteralStep Q e f y u →
    LiteralStep Q e f z v → (StepSum Q e f x y z ↔ StepSum Q e f x u v)
  times_zero : ∀ x o, LiteralPoint Q e f x → Origin Q o → StepProduct Q e f x o o
  times_step : ∀ x y u z v, LiteralPoint Q e f x → LiteralStep Q e f y u →
    LiteralPoint Q e f z → Plus Q e f x z v →
    (StepProduct Q e f x y z ↔ StepProduct Q e f x u v)

theorem IntegerSteps.units (h : IntegerSteps Q e f) : UnitSteps Q e f :=
  ⟨h.draw,h.plus_zero,h.plus_step,h.times_zero,h.times_step⟩

namespace UnitSteps
variable (u : UnitSteps Q e f)
include u

theorem first (ho : Origin Q o) (d : LeanDrawings Q e f i) : Numeral Q e f 1 e := by
  obtain ⟨x,hx⟩ := d.sum o e ⟨.zero,ho⟩ ⟨.one,rfl⟩
  have hn : Numeral Q e f 1 x := ⟨o,ho,hx⟩
  have hs : LiteralStep Q e f o x := ⟨0,ho,hn⟩
  have hl : LiteralPoint Q e f o := ⟨0,ho⟩
  have hc := (u.plus_step o o x o x hl hs hs).mp (u.plus_zero o o hl ho)
  exact ((hc.2 e).mp hx).symm ▸ hn

omit u in
private theorem numeral_drawn {n : Nat} {x : X} (h : Numeral Q e f n x) :
    Drawn Q e f i x := by
  induction n generalizing x with
  | zero => exact ⟨.zero,h⟩
  | succ n ih =>
    obtain ⟨y,hy,hp⟩ := h
    obtain ⟨t,ht⟩ := ih hy
    exact ⟨.add t .one,y,ht,e,rfl,hp⟩

private theorem after (ho : Origin Q o) (d : LeanDrawings Q e f i) (n : Nat) :
    PointNatLE Q e f n n ∧ PointNatLE Q e f n n.succ := by
  obtain ⟨x,hx⟩ := u.draw (Int.ofNat n)
  obtain ⟨z,hz⟩ := d.sum x e (numeral_drawn (n:=n) hx) ⟨.one,rfl⟩
  exact ⟨⟨x,hx,x,hx,.inl rfl⟩,⟨x,hx,z,⟨x,hx,hz⟩,.inr ⟨0,e,u.first ho d,hz⟩⟩⟩

omit u in
private theorem zero_times (d : LeanDrawings Q e f i) (p : LeanPencils Q e f)
    (ho : Origin Q o) {x : X} (hx : Drawn Q e f i x) : Times Q e f o x o := by
  obtain ⟨_,_,a,_,ha,_⟩ := d.sum o o ⟨.zero,ho⟩ ⟨.zero,ho⟩
  obtain ⟨_,_,b,_,hb,_⟩ := d.sum e x ⟨.one,rfl⟩ hx
  obtain rfl := p.strip o o a ho ha
  exact ⟨_,_,ha,hb,.inr (fun ⟨z,_,hz⟩ => ho z hz)⟩

private theorem collapse (d : LeanDrawings Q e f i) (p : LeanPencils Q e f)
    (ho : Origin Q o) {n : Nat} (hn : Numeral Q e f n.succ o) :
    PointEncoded Q e f i ⟨0,0,n⟩ o ∧ PointEncoded Q e f i ⟨0,0,n⟩ e ∧
      ∀ m, PointNear Q e f ⟨0,0,n⟩ ⟨0,0,n⟩ m := by
  let c : GaussianCode := ⟨0,0,n⟩
  have hl : LiteralPoint Q e f o := ⟨0,ho⟩
  have hz : IntegerTerm.Draw Q e f (.lit 0) o := ho
  have hn0 : IntegerTerm.Draw Q e f (.nat 0) o := ho
  have he : IntegerTerm.Draw Q e f .one e := rfl
  have hd : IntegerTerm.Draw Q e f (IntegerTerm.denominator c) o := by
    obtain ⟨a,ha,hp⟩ := hn
    exact ⟨a,ha,e,rfl,hp⟩
  have hoo := (u.times_zero _ _ hl ho o).mpr rfl
  have heo := (u.times_zero _ _ ⟨1,u.first ho d⟩ ho o).mpr rfl
  have hoe := zero_times d p ho (x:=e) ⟨.one,rfl⟩
  have hplus := ((u.plus_zero _ _ hl ho).1 _).mpr rfl
  have hleft : IntegerTerm.Draw Q e f (.mul (.lit 0) .one) o := ⟨o,hz,e,he,hoe⟩
  have hright : IntegerTerm.Draw Q e f (.mul (.nat 0) (PointCode.den c)) o :=
    ⟨o,hn0,o,hd,hoo⟩
  have hh := show IntegerTerm.Equal Q e f (.mul (.lit 0) .one) (.mul (.nat 0) (PointCode.den c))
    from ⟨o,hleft,hright⟩
  refine ⟨⟨.zero,⟨hh,hh⟩,ho⟩,⟨.one,⟨⟨o,hleft,e,he,o,hd,heo⟩,hh⟩,rfl⟩,fun m => ?_⟩
  let t : IntegerTerm := .mul (.lit 0) (IntegerTerm.denominator c)
  have ht : IntegerTerm.Draw Q e f t o := ⟨o,hz,o,hd,hoo⟩
  have hx : IntegerTerm.Draw Q e f (.sub t t) o := ⟨o,ht,o,ht,hplus⟩
  have hs : IntegerTerm.Draw Q e f (.mul (.sub t t) (.sub t t)) o := ⟨o,hx,o,hx,hoo⟩
  have hq : IntegerTerm.Draw Q e f (.mul (IntegerTerm.denominator c) (IntegerTerm.denominator c)) o :=
    ⟨o,hd,o,hd,hoo⟩
  obtain ⟨y,hy⟩ := u.draw (Int.ofNat m.succ)
  have hym : Numeral Q e f m.succ y := hy
  have hty := zero_times d p ho (numeral_drawn hym)
  obtain ⟨v,hv,hp⟩ := hym
  exact ⟨o,⟨o,⟨o,hs,o,hs,hplus⟩,y,⟨v,hv,e,he,hp⟩,hty⟩,o,⟨o,hq,o,hq,hoo⟩,n,o,hn,hplus⟩

end UnitSteps

private def phase : Nat → Bool
  | .zero => true
  | .succ n => !(phase n)

private def alternating (o e : X) (n : Nat) := if phase n then o else e

private theorem consecutive (o e : X) (n : Nat) :
    (alternating o e n=o ∧ alternating o e n.succ=e) ∨
    (alternating o e n=e ∧ alternating o e n.succ=o) := by
  unfold alternating
  rw [phase]
  cases phase n with
  | true => exact .inl ⟨rfl,rfl⟩
  | false => exact .inr ⟨rfl,rfl⟩

theorem PointTests.apart (h : PointTests Q e f i) (p : LeanPencils Q e f)
    (d : LeanDrawings Q e f i) (u : UnitSteps Q e f) :
    ∀ n x, Numeral Q e f (Nat.succ n) x → ¬ Origin Q x := by
  intro n o hn ho
  obtain ⟨h₀,h₁,hc⟩ := u.collapse d p ho hn
  have rapid (v : Nat → X) (hv : ∀ n, v n=o ∨ v n=e) : PointRapid Q e f i v := by
    refine ⟨fun _ => ⟨0,0,n⟩,fun m => ?_,fun m _ _ _ _ => hc m⟩
    exact (hv m).elim (fun eq => eq.symm ▸ h₀) (fun eq => eq.symm ▸ h₁)
  have alt : PointRapid Q e f i (alternating o e) :=
    rapid _ (fun m => (consecutive o e m).imp And.left And.left)
  obtain ⟨z,hz⟩ := h.finish alt
  have common (x : X) (hx : x=o ∨ x=e) (hs : Conjugate Q e f x x) : Conjugate Q e f x z := by
    have hr := rapid (fun _ => x) (fun _ => hx)
    have ht : PointTends Q e f i (fun _ => x) z := by
      intro c hc
      obtain ⟨m,hm⟩ := hz c hc
      obtain ⟨h0,h1⟩ := u.after ho d m
      have ex : ∃ r, PointNatLE Q e f m r ∧ alternating o e r=x := by
        rcases consecutive o e m with ⟨a,b⟩|⟨a,b⟩
        · exact hx.elim (fun e => ⟨m,h0,a.trans e.symm⟩) (fun e => ⟨_,h1,b.trans e.symm⟩)
        · exact hx.elim (fun e => ⟨_,h1,b.trans e.symm⟩) (fun e => ⟨m,h0,a.trans e.symm⟩)
      obtain ⟨r,hr,he⟩ := ex
      exact ⟨0,fun _ _ => he ▸ hm r hr⟩
    exact h.conjugate ⟨hr,fun _ _ => ⟨0,fun _ _ => .inl rfl⟩⟩ ⟨hr,ht⟩ (fun _ => hs)
  have s₀ := common o (.inl rfl) (d.fixZero _ ho)
  have s₁ := common e (.inr rfl) d.fixOne
  obtain ⟨_,_,_,_,hg,_⟩ := d.sum e o ⟨.one,rfl⟩ ⟨.zero,ho⟩
  exact d.unit ((p.strip_eq (p.same_star s₀ s₁) s₀.1 ho hg).symm ▸ ho)

theorem UnitSteps.steps (u : UnitSteps Q e f) (h : PointTests Q e f i)
    (p : LeanPencils Q e f) (d : LeanDrawings Q e f i) : IntegerSteps Q e f :=
  ⟨u.draw,h.apart p d u,u.plus_zero,u.plus_step,u.times_zero,u.times_step⟩

#print axioms UnitSteps
#print axioms IntegerSteps.units
#print axioms UnitSteps.first
#print axioms PointTests.apart
#print axioms UnitSteps.steps
end Concise.NativeIncidenceDiagram
