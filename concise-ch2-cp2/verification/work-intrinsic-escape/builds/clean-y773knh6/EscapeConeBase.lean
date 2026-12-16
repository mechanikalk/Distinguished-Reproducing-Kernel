import EscapeNum
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
namespace Escape

/- A quadratic step tests the old coordinate and excludes a nonzero
   second coordinate over zero. In particular the old cone is reflected. -/
def PosDec (F : Type) [Base F] := ∀ a : F, Decidable (Base.pos a)

def rationalDec : PosDec Rational.Q :=
  fun a => Nat.decLe (Rational.unpack a).num.b (Rational.unpack a).num.a

def quadraticDec {F : Type} [Base F] (dec : PosDec F) (x : F)
    (h : ∀ r : F, r*r ≠ Base.one + x*x) : PosDec (Quadratic.Ext x h) := by
  intro a
  change Decidable (Base.pos a.re ∧ (a.re = Base.zero → a.im = Base.zero))
  letI := dec a.re
  exact inferInstance

def requestDec (L : Level) (x : L.F) (dec : PosDec L.F) :
    @PosDec (request grow L x).target (request grow L x).base := by
  unfold request
  cases Roots.find (Base.one + x*x) with
  | inl _ => exact dec
  | inr h => exact quadraticDec dec x h.down

noncomputable def stageDec : (n : Nat) → PosDec (stages grow rationalLevel n).L.F :=
  Nat.rec (motive := fun n => PosDec (stages grow rationalLevel n).L.F) rationalDec
    (fun n dec =>
      let S := stages grow rationalLevel n
      requestDec S.L (S.read n) dec)

def cone (x : Ground) : Prop :=
  Base.pos (closure.read (index (closure.key x)) (closure.key x))

noncomputable def coneDec (x : Ground) : Decidable (cone x) :=
  stageDec (index (closure.key x)) (closure.read _ (closure.key x))

theorem request_pos (L : Level) (x a : L.F) :
    let r := request grow L x
    letI : Base r.target := r.base
    Base.pos (r.emb.send a) ↔ Base.pos a := by
  unfold request
  cases Roots.find (Base.one + x*x) with
  | inl _ => exact Iff.rfl
  | inr h => exact ⟨fun w => w.1,fun w => ⟨w,fun _ => rfl⟩⟩

theorem embed_pos (n : Nat) (a : closure.At n) :
    Base.pos ((closure.emb n).send a) ↔ Base.pos a :=
  request_pos (closure.level n).L ((closure.level n).read n) a

theorem later_pos {n m : Nat} (le : n ≤ m) (a : closure.At n) :
    ∃ b : closure.At m, closure.atStage m b = closure.atStage n a ∧ (Base.pos b ↔ Base.pos a) := by
  induction le with
  | refl => exact ⟨a,rfl,Iff.rfl⟩
  | @step m _ ih =>
    obtain ⟨b,eq,pos⟩ := ih
    exact ⟨_,(closure.embed_next m b).trans eq,(embed_pos m b).trans pos⟩

/- Compare any representative and the canonical reading in a common stage. -/
theorem cone_at (n : Nat) (a : closure.At n) :
    cone (closure.atStage n a) ↔ Base.pos a := by
  let x := closure.atStage n a
  let m := index (closure.key x)
  obtain ⟨b,eb,pb⟩ := later_pos (Nat.le_add_right n m) a
  obtain ⟨c,ec,pc⟩ := later_pos (Nat.le_add_left m n) (closure.read m (closure.key x))
  have eq := closure.at_inj (n+m) ((ec.trans (closure.read_key x (Nat.le_refl m))).trans eb.symm)
  exact pc.symm.trans (eq.symm ▸ pb)

theorem cone_square (x : Ground) : cone (x*x) := by
  change cone (closure.mul x x)
  obtain ⟨n,a,rfl⟩ := closure.represent x
  rw [closure.at_mul]
  exact (cone_at _ _).mpr (Base.pos_square a)

theorem cone_add {x y : Ground} : cone x → cone y → cone (x+y) := by
  change cone x → cone y → cone (closure.add x y)
  obtain ⟨n,a,b,rfl,rfl⟩ := closure.represent2 x y
  rw [closure.at_add]
  exact fun ha hb => (cone_at _ _).mpr (Base.pos_add a b ((cone_at _ _).mp ha) ((cone_at _ _).mp hb))

theorem cone_cancel {x y : Ground} : cone x → cone y → x+y=𝟘 → x=𝟘 := by
  change cone x → cone y → closure.add x y=closure.zero → x=closure.zero
  obtain ⟨n,a,b,rfl,rfl⟩ := closure.represent2 x y
  rw [closure.at_add,closure.zero_at n]
  intro ha hb eq
  exact congrArg (closure.atStage n) (Base.pos_cancel a b ((cone_at _ _).mp ha)
    ((cone_at _ _).mp hb) (closure.at_inj n eq))

#print axioms PosDec
#print axioms rationalDec
#print axioms quadraticDec
#print axioms requestDec
#print axioms stageDec
#print axioms cone
#print axioms coneDec
#print axioms request_pos
#print axioms embed_pos
#print axioms later_pos
#print axioms cone_at
#print axioms cone_square
#print axioms cone_add
#print axioms cone_cancel
end Escape
end Concise.FieldModel
