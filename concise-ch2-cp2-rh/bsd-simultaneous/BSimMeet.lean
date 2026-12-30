import BSimOrder
import BSimExtract
import BSimLine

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

/-- Intersect a closed family already reached in each free span with
    the pole family at one new prime. For a chord the two inputs are
    already in E₀, so closure keeps its third position there. -/
theorem bsim_add (w : rw_marked Q e o f M D P) {E₀ : X → Prop}
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) (prime : CountPrime Q e o n)
    (old : BUClosed Q e o A B C) (closed : BUClosed Q e o A B E₀)
    (supply : ∀ u, BULive Q e o A B u → BUFree Q e o A B C u →
      ∃ z, E₀ z ∧ BUSpan Q e o A B C u z ∧ BUFree Q e o A B C z)
    (pt : BULive Q e o A B x) (free : BUFree Q e o A B C x) :
    ∃ z, E₀ z ∧ BPoAt Q e o n n z ∧ BUSpan Q e o A B C x z ∧ BUFree Q e o A B C z := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨r,hr,hn⟩ := cd_mul w hh prime.1
  obtain ⟨s,rs⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨F,list,order,inside⟩ := bsim_order w old closed supply pt free (rc_succ hr rs)
  rcases bsim_extract w prime hA hB mask nh hn rs list with
    ⟨a,b,ab,hit⟩|⟨a,b,u,v,z,ab,uv,ne,line,hit⟩
  · obtain ⟨ea,xa,no⟩ := inside a b ab
    exact ⟨a,ea,hit,xa,bu_replace free xa no⟩
  obtain ⟨ea,xa,_⟩ := inside a b ab
  obtain ⟨eu,xu,_⟩ := inside u v uv
  have xz := (bu_span w old pt).2.2 a u z xa xu line
  exact ⟨z,closed.2.2 a u z ea eu line,hit,xz,bu_replace free xz
    (fun cz => order a b u v ab uv ne (bpo_back w line cz))⟩

/-- Impose all the prime divisors of a count at the same position. -/
theorem bsim_meet (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (old : BUClosed Q e o A B C) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∀ x, BULive Q e o A B x → BUFree Q e o A B C x →
      ∃ z, BULive Q e o A B z ∧ (∀ p, CountPrime Q e o p → CountDvd Q e o p t → BPoAt Q e o p p z) ∧
        BUSpan Q e o A B C x z ∧ BUFree Q e o A B C z := by
  refine count_prime_induction w ht nt (fun t => ∀ x, BULive Q e o A B x →
    BUFree Q e o A B C x → ∃ z, BULive Q e o A B z ∧ (∀ p, CountPrime Q e o p → CountDvd Q e o p t → BPoAt Q e o p p z) ∧
      BUSpan Q e o A B C x z ∧ BUFree Q e o A B C z) ?_ ?_
  · intro a ae x pt free
    refine ⟨x,pt,?_,bu_seed,free⟩
    rintro p hp ⟨d,hd,pd⟩
    exact (hp.2.2.1 (factor_one w hp.1 hd (am_move w pd am_refl am_refl ae)).1).elim
  intro n a b hn ha _ ih na x pt free
  let E₀ := fun z => BULive Q e o A B z ∧
    (∀ p, CountPrime Q e o p → CountDvd Q e o p a → BPoAt Q e o p p z)
  have closed : BUClosed Q e o A B E₀ := by
    refine ⟨fun _ hz => hz.1,fun _ _ hz zu => ⟨bu_live_move w hz.1 zu,
      fun p hp pa => bpo_move w (hz.2 p hp pa) zu⟩,?_⟩
    intro u v z eu ev line
    refine ⟨(bu_live_closed w).2.2 u v z eu.1 ev.1 line,?_⟩
    intro p hp pa
    have ep : BPEven Q e o p p := ⟨e,.inl (count_one w),am_one_right w (cd_axis w hp.1)⟩
    exact ((bsim_closed w hp hA hB (.inl hp.1) ep).2.2 u v z
      ⟨eu.1,eu.2 p hp pa⟩ ⟨ev.1,ev.2 p hp pa⟩ line).2
  have supply : ∀ u, BULive Q e o A B u → BUFree Q e o A B C u →
      ∃ z, E₀ z ∧ BUSpan Q e o A B C u z ∧ BUFree Q e o A B C z := by
    intro u live fresh
    obtain ⟨z,hz,all,uz,fz⟩ := ih u live fresh
    exact ⟨z,⟨hz,all⟩,uz,fz⟩
  obtain ⟨z,ez,pole,xz,fz⟩ := bsim_add w hA hB mask nh hn old closed supply pt free
  refine ⟨z,ez.1,?_,xz,fz⟩
  intro p hp pb
  rcases count_euclid w hp hn.1 ha na pb with ⟨d,hd,pd⟩|pa
  · have de := (hn.2.2.2 p d hp.1 hd pd).resolve_left hp.2.2.1
    have pn := am_congr w (am_one_right w (cd_axis w hp.1)) pd am_refl (am_rev de)
    obtain ⟨l,m,k,nz,hm,ml,hk,miss⟩ := pole
    refine ⟨l,m,k,am_move w nz (am_rev pn) am_refl am_refl,hm,ml,hk,?_⟩
    rintro ⟨u,hu,pu⟩
    exact miss ⟨u,hu,am_move w pu pn am_refl am_refl⟩
  exact ez.2 p hp pa

#print axioms bsim_add
#print axioms bsim_meet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
