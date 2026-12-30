import BMoReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Use the same exponent on both signs. For each magnification m,
    require |m M(i)|^k ≤ c i^(2k-1) at late positive indices. -/
def BRvPower (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∃ l k b, rc_count Q e o l ∧ IntrinsicSum Q l e k ∧ IntrinsicSum Q l k b ∧
    ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      ∃ c d, rc_count Q e o c ∧ rc_count Q e o d ∧
        ∀ i v x p z, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o d i →
          BOTotal Q e o G i v → am_mul Q e o m v x → rpow_at Q e o i b p →
          am_mul Q e o c p z →
          ∃ a u, rc_count Q e o a ∧ Box Q e o x a ∧ rpow_at Q e o a k u ∧ Within Q e o u z

/-- A single power bound at unit magnification suffices. -/
theorem brv_power (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k) (sum : IntrinsicSum Q l k b)
    (hc : rc_count Q e o c) (hd : rc_count Q e o d)
    (bound : ∀ i v p z, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o d i →
      BOTotal Q e o G i v → rpow_at Q e o i b p → am_mul Q e o c p z →
      ∃ a u, rc_count Q e o a ∧ Box Q e o v a ∧ rpow_at Q e o a k u ∧ Within Q e o u z) :
    BRvPower Q e o G := by
  refine ⟨l,k,b,hl,lk,sum,?_⟩
  intro m hm _
  obtain ⟨g,mg,hg⟩ := bmo_pow w hm (rc_succ hl lk)
  obtain ⟨h,hh,gc⟩ := cd_mul w hg hc
  refine ⟨h,d,hh,hd,?_⟩
  intro i v x p z hi ni di read mv ip hp
  obtain ⟨t,_,cp⟩ := cd_mul w hc (bmo_count w hi ip)
  obtain ⟨a,u,ha,va,au,ut⟩ := bound i v p t hi ni di read ip cp
  obtain ⟨y,hy,ma⟩ := cd_mul w hm ha
  obtain ⟨s,_,gu⟩ := cd_mul w hg (bmo_count w ha au)
  exact ⟨y,s,hy,bq_box_mul w (be_self w hm) va mv ma,(rpow_product w ma mg au).mpr gu,
    be_mono w hg ut gu (bhc_assoc w gc cp hp)⟩

/-- The bound uses only the unscaled signed total. -/
def BRvSaving (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∃ l k b c d, rc_count Q e o l ∧ IntrinsicSum Q l e k ∧ IntrinsicSum Q l k b ∧
    rc_count Q e o c ∧ rc_count Q e o d ∧
    ∀ i v p z, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o d i →
      BOTotal Q e o G i v → rpow_at Q e o i b p → am_mul Q e o c p z →
      ∃ a u, rc_count Q e o a ∧ Box Q e o v a ∧ rpow_at Q e o a k u ∧ Within Q e o u z

theorem brv_magnify (w : rw_marked Q e o f M D P) :
    BRvSaving Q e o G ↔ BRvPower Q e o G := by
  constructor
  · rintro ⟨_,_,_,_,_,hl,lk,sum,hc,hd,bound⟩
    exact brv_power w hl lk sum hc hd bound
  rintro ⟨l,k,b,hl,lk,sum,all⟩
  obtain ⟨c,d,hc,hd,bound⟩ := all e (count_one w) (am_one_live w)
  exact ⟨l,k,b,c,d,hl,lk,sum,hc,hd,
    fun i v p z hi ni di obs => bound i v v p z hi ni di obs am_one_left⟩

#print axioms BRvPower
#print axioms brv_power
#print axioms BRvSaving
#print axioms brv_magnify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
