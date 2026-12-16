import EscapeConeBase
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

noncomputable def stageNum (F : Type) [Base F] : Nat → F :=
  Nat.rec (motive := fun _ => F) Base.zero (fun _ x => x + Base.one)

def ArchCone (F : Type) [Base F] :=
  ∀ x : F, Base.pos x → (∀ n, Base.pos (Base.one + -(stageNum F n * x))) → x=Base.zero

section
open Rational

theorem rational_num (n : Nat) :
    stageNum Rational.Q n = pack ⟨⟨n,0⟩,1,Nat.zero_lt_one⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change plus (stageNum Rational.Q n) (pack Raw.one) = _
    rw [ih,plus_pack]
    apply congrArg pack
    refine Raw.ext ?_ rfl
    change (Diff.mk (n*1+1) 0) = Diff.mk (n+1) 0
    rw [Nat.mul_one]

/- If (a-b)/d is strictly positive, its (d+1)-fold multiple exceeds one. -/
theorem rational_bound (x : Raw) (n : Nat)
    (u : Base.pos (Base.one + -(stageNum Rational.Q n * pack x))) :
    n*x.num.a ≤ x.den + n*x.num.b := by
  change nn (plus (pack Raw.one) (neg (times (stageNum Rational.Q n) (pack x)))) at u
  rw [rational_num,times_pack,neg_pack,plus_pack] at u
  have v := Raw.nn_congr (unpack_pack _) u
  change 0*(1*x.den) + (n*x.num.a+0*x.num.b)*1 ≤
    1*(1*x.den) + (n*x.num.b+0*x.num.a)*1 at v
  rw [Nat.zero_mul,Nat.zero_add,Nat.mul_one,Nat.zero_mul,Nat.add_zero,
    Nat.one_mul,Nat.one_mul,Nat.mul_one,Nat.zero_mul,Nat.add_zero] at v
  exact v

theorem rational_arch : ArchCone Rational.Q := by
  intro x hx bound
  let r := unpack x
  have hr : pack r = x := pack_unpack x
  have le : r.num.b ≤ r.num.a := hx
  have rev : r.num.a ≤ r.num.b := by
    apply Nat.le_of_not_gt
    intro lt
    have u := bound (r.den+1)
    rw [← hr] at u
    have low : (r.den+1)*(r.num.b+1) ≤ (r.den+1)*r.num.a := Nat.mul_le_mul_left _ lt
    rw [Nat.mul_succ,Nat.add_comm] at low
    exact Nat.not_le_of_lt (Nat.add_lt_add_right (Nat.lt_succ_self r.den) ((r.den+1)*r.num.b))
      (Nat.le_trans low (rational_bound r _ u))
  exact hr.symm.trans ((pack_eq r Raw.zero).mpr ((Raw.eqv_zero r).mpr (Nat.le_antisymm rev le)))
end

theorem embed_num {F G : Type} [Base F] [Base G] (e : Emb F G) (n : Nat) :
    stageNum G n = e.send (stageNum F n) := by
  induction n with
  | zero => exact e.zero.symm
  | succ n ih =>
    change stageNum G n + Base.one = e.send (stageNum F n + Base.one)
    rw [ih,e.add,e.one]

/- The constant coordinate inherits every bound because the natural
   multipliers have vanishing second coordinate. -/
theorem quadratic_arch {F : Type} [Base F] (arch : ArchCone F) (x : F)
    (h : ∀ r : F, r*r ≠ Base.one + x*x) : ArchCone (Quadratic.Ext x h) := by
  intro y hy bound
  have z : y.re = Base.zero := by
    apply arch y.re hy.1
    intro n
    have v := bound n
    rw [embed_num (Quadratic.emb x h)] at v
    have k := v.1
    change Base.pos (Base.one + -(stageNum F n * y.re +
      (Base.one + x*x)*(Base.zero * y.im))) at k
    rw [Base.zero_mul,Base.mul_zero,Base.add0] at k
    exact k
  exact Quadratic.coordinates z (hy.2 z)

theorem request_arch (L : Level) (x : L.F) (arch : ArchCone L.F) :
    @ArchCone (request grow L x).target (request grow L x).base := by
  unfold request
  cases Roots.find (Base.one + x*x) with
  | inl _ => exact arch
  | inr h => exact quadratic_arch arch x h.down

theorem stage_arch (n : Nat) : ArchCone (stages grow rationalLevel n).L.F := by
  induction n with
  | zero => exact rational_arch
  | succ n ih =>
    let S := stages grow rationalLevel n
    exact request_arch S.L (S.read n) ih

theorem num_at (m n : Nat) : num n = closure.atStage m (stageNum (closure.At m) n) := by
  induction n with
  | zero => exact closure.zero_at m
  | succ n ih =>
    change closure.add (num n) closure.one = _
    rw [ih,closure.one_at m,closure.at_add]
    rfl

theorem bounds_at (m : Nat) (a : closure.At m) (P : Ground → Prop)
    (read : ∀ b, P (closure.atStage m b) ↔ Base.pos b)
    (u : ∀ n, P (closure.add closure.one (closure.neg (closure.mul (num n) (closure.atStage m a))))) :
    ∀ n, Base.pos (Base.one + -(stageNum (closure.At m) n * a)) := by
  intro n
  have k := u n
  rw [num_at m n,closure.at_mul,closure.at_neg,closure.one_at m,closure.at_add] at k
  exact (read _).mp k

theorem cone_arch (x : Ground) (h : cone x) (u : ∀ n, cone (𝟙 + -(num n * x))) : x=𝟘 := by
  change ∀ n, cone (closure.add closure.one (closure.neg (closure.mul (num n) x))) at u
  obtain ⟨m,a,rfl⟩ := closure.represent x
  have eq : a = Base.zero := by
    refine stage_arch m a ((cone_at m a).mp h) ?_
    refine bounds_at m a cone (cone_at m) ?_
    assumption
  exact (congrArg (closure.atStage m) eq).trans (closure.zero_at m).symm

#print axioms stageNum
#print axioms ArchCone
#print axioms rational_num
#print axioms rational_bound
#print axioms rational_arch
#print axioms embed_num
#print axioms quadratic_arch
#print axioms request_arch
#print axioms stage_arch
#print axioms num_at
#print axioms bounds_at
#print axioms cone_arch
end Escape
end Concise.FieldModel
