import AbcFanForce
import AbcFanCount

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {W : X}

/-- Divisibility of the squares recovers divisibility of the
    original counts. The gcd g gives g t | t² | g². -/
theorem abc_fan_root (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (tt : am_mul Q e o t t a) (xx : am_mul Q e o x x b)
    (ab : CountDvd Q e o a b) : CountDvd Q e o t x := by
  obtain ⟨g,gcd⟩ := count_gcd w ht hx
  have ng : ¬ SameRow Q g o := by
    obtain ⟨_,_,gy⟩ := gcd.2.1
    exact fun go => nt ((am_zero w gy).mpr (.inl go))
  obtain ⟨h,_,gg⟩ := cd_mul w gcd.1 gcd.1
  obtain ⟨i,_,gt⟩ := cd_mul w gcd.1 ht
  have sq := abc_first_gcd w ht nt hx nx gcd tt xx gg
  have ha := count_mul w ht ht tt
  have ah := count_greatest w sq ha (cd_self w ha) ab
  have ia := abc_dvd_product w gcd.2.1 (cd_self w ht) gt tt
  exact cd_trans w (abc_dvd_cancel w ng gt gg (cd_trans w ia ah) ht) gcd.2.2.1

/-- Observe just the squares of divisors of a single input.
    No selection or decomposition is tested on the observed row. -/
def AbcFanDivisor (Q : X → X → Prop) (e o l u v x c : X) : Prop :=
  (∃ z, rc_count Q e o z ∧ CountDvd Q e o z x ∧ am_mul Q e o z z c) ∧
    Within Q e o u c ∧ Within Q e o c v ∧ CongruentCount Q e o l u c

/-- Every lift is represented by a divisor square of the same x. -/
def AbcFanFull (Q : X → X → Prop) (e o l m u v x : X) : Prop :=
  ∀ y, CongruentCount Q e o l u y →
    ∃ c, AbcFanDivisor Q e o l u v x c ∧ CongruentCount Q e o m c y

theorem abc_fan_full (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (lm : CountDvd Q e o l m)
    (cover : AbcFanCover Q e o d j l m u v)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (pass : AbcFirstPass Q e o j v x) :
    AbcFanFull Q e o l m u v x := by
  obtain ⟨b,xx,all⟩ := pass
  intro y uy
  obtain ⟨c,⟨hc,pick,⟨z,hz,zz⟩,_⟩,uc,cv,cy⟩ := cover.2 y uy
  have cb := all c hc cv pick
  have nz : ¬ SameRow Q z o := by
    obtain ⟨_,_,_,_,_,_,_,ha,hb,na,_,sum,_⟩ := pick
    exact fun zo => abc_add_live w ha hb na sum ((am_zero w zz).mpr (.inl zo))
  exact ⟨c,⟨⟨z,hz,abc_fan_root w hz nz hx nx zz xx cb,zz⟩,uc,cv,
    residue_trans w hl uy (crt_restrict w hl nl lm (residue_symm cy))⟩,cy⟩

/-- A bound on these distinct rows costs at least p. -/
theorem abc_fan_lower (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (pl : am_mul Q e o p l m) (hu : rc_count Q e o u)
    (full : AbcFanFull Q e o l m u v x)
    (bound : AbcAtMost Q e o W (fun c a b =>
      SameRow Q c a ∧ SameRow Q c b ∧ AbcFanDivisor Q e o l u v x c)) :
    Within Q e o p W :=
  abc_fan_count w hp hl nl pl hu (AbcFanDivisor Q e o l u v x) full bound

#print axioms abc_fan_root
#print axioms AbcFanDivisor
#print axioms AbcFanFull
#print axioms abc_fan_full
#print axioms abc_fan_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
