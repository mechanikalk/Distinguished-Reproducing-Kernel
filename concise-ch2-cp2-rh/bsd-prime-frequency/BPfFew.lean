import BPfTotal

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
variable {E₀ : X → Prop}

/-- A unit may be charged only where at most r distinct prime
    divisors pass the test C. Count every subcollection of passing
    primes by excluding divisors of t. The universal quantifier
    prevents a favorable exclusion from lowering the count.
    Testing all scans includes every finite list of such indices. -/
def BPfFew (Q : X → X → Prop) (e o : X) (C : X → Prop) (r a y : X) : Prop :=
  SameRow Q y o ∨ (SameRow Q y e ∧
    ∀ t x, rc_count Q e o t → ¬ SameRow Q t o →
      (∀ p, BPgPrime Q e o t p → CountDvd Q e o p a → C p) →
      BODiv Q e o (BPgUnit Q e o t) a x → Within Q e o x r)

theorem bpf_pos (w : rw_marked Q e o f M D P)
    (hit : BPfFew Q e o C r a y) : rc_count Q e o y ∧ Within Q e o y e := by
  rcases hit with yo|⟨ye,_⟩
  · exact ⟨rc_null yo,e,count_one w,an_swap w ((rc_add_zero w yo).mpr am_refl)⟩
  exact ⟨count_move w (count_one w) (am_rev ye),o,rc_null am_refl,(rc_add_zero w am_refl).mpr ye⟩

/-- If every prime away from t passes, the number of exceptions Y
    satisfies S_h(n) Y ≤ 2(r+t+1)n². The sum S_h is still measured
    with the original mask, including its exceptional retained primes. -/
theorem bpf_few (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hr : rc_count Q e o r)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (pass : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t → C p)
    (rt : IntrinsicSum Q r t d) (dj : IntrinsicSum Q d e j) (jj : IntrinsicSum Q j j k)
    (hn : rc_count Q e o n)
    (full : BOScan Q e o (BODiv Q e o (BPgUnit Q e o h)) o n s)
    (read : BOScan Q e o (BPfFew Q e o C r) o n y)
    (nn : am_mul Q e o n n m) (km : am_mul Q e o k m v)
    (sy : am_mul Q e o s y u) : Within Q e o u v := by
  have hd := count_add w hr ht rt
  refine bpf_average w (count_one w) hh hd hn (fun _ _ _ _ hit => (bpf_pos w hit).1)
    (fun _ _ _ _ _ hit => (bpf_pos w hit).2) ?_ full read
    (am_one_right w (cd_axis w hn)) nn dj jj km sy
  rintro a x y u v ha na _ read (yo|⟨ye,cap⟩) xy de
  · exact ⟨v,count_mul w hd (count_one w) de,an_swap w
      ((rc_add_zero w ((am_zero w xy).mpr (.inr yo))).mpr am_refl)⟩
  obtain ⟨b,all⟩ := (bo_repeat_data w (bpg_unit w (count_one w))).1 a ha na
  obtain ⟨c,cut⟩ := (bo_repeat_data w (bpg_unit w ht)).1 a ha na
  obtain ⟨g,xg,hg,_⟩ := bpf_restore w hh ha na read all
  obtain ⟨z,cz,_,zt⟩ := bpf_restore w ht ha na cut all
  have cr := cap t c ht nt (fun p good _ => pass p good.1 good.2) cut
  have xd := within_trans w ⟨g,hg,xg⟩ (bds_harmonic_add w cr (zt nt) cz rt)
  exact be_mono w (count_one w) xd
    (aq_comm w (am_move w xy am_refl ye am_refl) (cd_axis w (count_one w)))
    (aq_comm w de (cd_axis w (count_one w)))

#print axioms BPfFew
#print axioms bpf_pos
#print axioms bpf_few
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
