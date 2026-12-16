import StreamPole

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

/-- Fix any proposed ceiling first. Past a finite cutoff the return
    is under that ceiling exactly at the zeros of the denominator. -/
theorem pole_ceiling (hit : JointTail f (fun _ => 𝟘)) (hc : Cone c) :
    ∃ m : Nat, ∀ i, m ≤ i →
      (Cone (c + -(chartInv (f i)*(chartInv (f i))†)) ↔ f i=𝟘) := by
  obtain ⟨t,ht,nt,eq⟩ := split_tolerance (cone_one (F:=F)) Fld.one_ne_zero
  obtain ⟨u,hu,nu,b⟩ := bound_quotient ht nt (cone_join cone_one hc)
    (cone_strict cone_one hc Fld.one_ne_zero)
  obtain ⟨m,small⟩ := hit u hu nu
  refine ⟨m,?_⟩
  intro i hi
  constructor
  · intro cap
    rcases Fld.dec (f i) 𝟘 with z|nz
    · exact z
    have large := cone_join (cone_one (F:=F)) cap
    rw [←addA] at large
    have near : NearSq (f i) 𝟘 u := small i i hi hi
    have bad := scaled_slack large near b
    rw [neg_zero,add0,chartInv_nonzero nz,mulC (Fld.inv _),mulI nz] at bad
    apply False.elim
    apply no_unit_near ht nt eq
    unfold NearSq
    rw [neg_zero,add0]
    exact bad
  intro z
  rw [z,chartInv_zero,zero_mul,neg_zero,add0]
  exact hc

theorem pole_zero_tail (norm : JointTail (fun n => f n*(f n)†) (fun _ => 𝟙)) :
    JointTail (fun n => kkMinus (up (sm (f n) pe)) (up (sm (f n) pe))) (fun _ => 𝟘) := by
  refine tail_replace (tail_cubic (tail_add (tail_const 𝟙) (tail_neg norm)))
    (fun i => (pole_at_mark (f i)).symm) ?_
  intro i
  dsimp only
  rw [addN,cu,zero_mul,zero_mul]

theorem paired_equal (prod : a*b = -𝟙) : a*a = -𝟙 ↔ a=b := by
  have na : a≠𝟘 := by
    intro z
    rw [z,zero_mul] at prod
    exact Fld.one_ne_zero (neg_inj (prod.symm.trans neg_zero.symm))
  exact ⟨fun sq => mul_cancel na (sq.trans prod.symm),fun e => by rw [←e] at prod; exact prod⟩

/-- The single-slot negative diagonal tests whether the reciprocal
    partners have become the same transformation at this very index. -/
theorem pole_selects (join : JointTail f g) (sk : ∀ n, (f n)† = -(f n))
    (prod : ∀ n, f n*g n = -𝟙) (hc : Cone c) :
    let L := fun i => (negPoint (sm (f i) pe) (sm (f i) pe)).1
    ∃ m : Nat, ∀ i, m ≤ i → (Cone (c + -(L i*(L i)†)) ↔ f i=g i) := by
  intro L
  have sq : JointTail (fun n => f n*f n) (fun _ => -𝟙) :=
    tail_replace (tail_mul (tail_left join) join) (fun _ => rfl) prod
  obtain ⟨m,test⟩ := pole_ceiling (pole_zero_tail (tail_unit sk sq)) hc
  exact ⟨m,fun i hi => (test i hi).trans ((pole_iff_square (sk i)).trans (paired_equal (prod i)))⟩

theorem pole_compatible (join : JointTail f g) (sk : ∀ n, (f n)† = -(f n))
    (prod : ∀ n, f n*g n = -𝟙) (hc : Cone c)
    (hits : ∀ m : Nat, ∃ i, m ≤ i ∧
      let z := (negPoint (sm (f i) pe) (sm (f i) pe)).1
      Cone (c + -(z*z†))) :
    ∃ i : Nat, f i=g i ∧ CycleForms.Compatible (sm (f i)) ∧
      (∀ x y, compactPoint (sm (f i) x) (sm (f i) y) = compactPoint x y ∧
        negPoint (sm (f i) x) (sm (f i) y) = negPoint x y) := by
  obtain ⟨m,test⟩ := pole_selects join sk prod hc
  obtain ⟨i,hi,small⟩ := hits m
  have eq := (test i hi).mp small
  have sq := (paired_equal (prod i)).mpr eq
  exact ⟨i,eq,(exact_iff _).mpr ⟨_,sq,sk i,fun _ => rfl⟩,paired_tables (sk i) sq⟩

#print axioms pole_ceiling
#print axioms pole_zero_tail
#print axioms paired_equal
#print axioms pole_selects
#print axioms pole_compatible
end Concise.FieldModel.SectionLimit
