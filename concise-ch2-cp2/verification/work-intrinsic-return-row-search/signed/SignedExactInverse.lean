import SignedExactRecover
import SignedMate

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidencePlane (Origin Radial)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

variable {H J A B : X → X → Prop}

/-- Paired preservation of the actual readings reflects contact.
    A contact can have either orientation, so use the swapped pair
    for the second orientation. -/
theorem hs_exact_reflection
    (keep : ∀ H J, pmv_pair (Links K) H J → ∀ x y a b, H x a → J y b →
      ∀ z, K a b z ↔ K x y z) (p : pmv_pair (Links K) H J) :
    sc_pair (Links K) H J := by
  have swap : pmv_pair (Links K) J H :=
    ⟨p.2.1,p.1,fun {_ _ _ _} r s h => (p.2.2 s r (h.elim Or.inr Or.inl)).elim Or.inr Or.inl⟩
  refine ⟨p.1,p.2.1,?_⟩
  intro x y a b h j
  refine ⟨p.2.2 h j,?_⟩
  rintro (⟨z,w,r,c⟩|⟨z,w,r,c⟩)
  · exact .inl ⟨z,w,(keep _ _ p x y a b h j z).mp r,c⟩
  exact .inr ⟨z,w,(keep _ _ swap y x b a j h z).mp r,c⟩

theorem hs_exact_reverse (p : sc_pair Q H J) :
    pmv_pair Q (fun x y => H y x) (fun x y => J y x) :=
  ⟨⟨p.1.2.1,p.1.1,fun {_ _} h k => (p.1.2.2 h k).symm⟩,
   ⟨p.2.1.2.1,p.2.1.1,fun {_ _} h k => (p.2.1.2.2 h k).symm⟩,
   fun {_ _ _ _} h j => (p.2.2 h j).mpr⟩

/-- Pull a common output back along the second pair. The composite
    fixes the unit even if the original witnesses differed. -/
theorem hs_exact_cancel_input (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (unit : ∀ x y, am_mul Q e o e x y ↔ SameRow Q x y) (nz : ¬ SameRow Q a o)
    (h : am_mul Q e o a x z) (g : am_mul Q e o a y z) : SameRow Q x y := by
  obtain ⟨H,J,p,ea,xz⟩ := h.resolve_left (fun r => nz r.1)
  obtain ⟨A,B,q,ea',yz⟩ := g.resolve_left (fun r => nz r.1)
  let join (V W : X → X → Prop) (i j : X) := ∃ t, V i t ∧ W t j
  have chain {V W} (v : LineMotion Q V) (w : LineMotion Q W) : LineMotion Q (join V W) := by
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨t,it⟩ := v.1 i
      obtain ⟨j,tj⟩ := w.1 t
      exact ⟨j,t,it,tj⟩
    · intro j
      obtain ⟨t,tj⟩ := w.2.1 j
      obtain ⟨i,it⟩ := v.2.1 t
      exact ⟨i,t,it,tj⟩
    rintro _ _ ⟨t,it,tj⟩ k
    exact (v.2.2 it k).trans (w.2.2 tj k)
  have rev := hs_exact_reverse (reflect A B q)
  have both : pmv_pair Q (join H (fun i j => A j i)) (join J (fun i j => B j i)) := by
    refine ⟨chain p.1 rev.1,chain p.2.1 rev.2.1,?_⟩
    rintro _ _ _ _ ⟨_,h,r⟩ ⟨_,j,s⟩ hit
    exact rev.2.2 r s (p.2.2 h j hit)
  exact (unit x y).mp (.inr ⟨_,_,both,⟨a,ea,ea'⟩,⟨z,xz,yz⟩⟩)

/-- Reversing a pair supplies both products with the same unit.
    No decision about the zero rows is used. -/
theorem hs_exact_reciprocal (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (zero : Origin Q o) (live : ¬ Origin Q e) (ab : am_mul Q e o a b e) :
    ¬ SameRow Q a o ∧ ls_inverse Q e a b ∧ am_mul Q e o b a e := by
  have ne : ¬ SameRow Q e o := fun r => live (fun i h => zero i ((r i).mp h))
  obtain ⟨H,J,p,ea,be⟩ := ab.resolve_left (fun r => ne r.2)
  have rev := hs_exact_reverse (reflect H J p)
  have nz : ¬ SameRow Q a o := by
    intro ao
    apply live
    intro k ek
    obtain ⟨t,kt⟩ := p.2.1.1 k
    exact zero t ((ao t).mp (p.2.2 ea kt ek))
  exact ⟨nz,⟨_,_,p,ea,be⟩,.inr ⟨_,_,rev,be,ea⟩⟩

/-- A reciprocal reverses the action on every name. To compare a
    different witness of a, first find its preimage of e. -/
theorem hs_exact_undo (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (zero : Origin Q o) (live : ¬ Origin Q e)
    (unit : ∀ x y, am_mul Q e o e x y ↔ SameRow Q x y)
    (ab : am_mul Q e o a b e) (ax : am_mul Q e o a x y) : am_mul Q e o b y x := by
  have nz := (hs_exact_reciprocal reflect zero live ab).1
  obtain ⟨H,J,p,ea,xy⟩ := ax.resolve_left (fun r => nz r.1)
  obtain ⟨t,te⟩ := p.1.2.1 e
  have tb := hs_exact_cancel_input reflect unit nz (.inr ⟨H,J,p,ea,te⟩) ab
  exact hs_exact_alias tb (fun _ => Iff.rfl)
    (.inr ⟨_,_,hs_exact_reverse (reflect H J p),te,xy⟩)

theorem hs_exact_roundtrip (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (zero : Origin Q o) (live : ¬ Origin Q e)
    (unit : ∀ x y, am_mul Q e o e x y ↔ SameRow Q x y)
    (ab : am_mul Q e o a b e) (x z : X) :
    (∃ y, am_mul Q e o a x y ∧ am_mul Q e o b y z) ↔ SameRow Q x z := by
  obtain ⟨nz,⟨H,J,p,ea,_⟩,ba⟩ := hs_exact_reciprocal reflect zero live ab
  constructor
  · rintro ⟨y,ax,by'⟩
    exact hs_exact_cancel_input reflect unit nz ax (hs_exact_undo reflect zero live unit ba by')
  intro xz
  obtain ⟨y,xy⟩ := p.1.1 x
  have ax : am_mul Q e o a x y := .inr ⟨H,J,p,ea,xy⟩
  exact ⟨y,ax,hs_exact_alias (fun _ => Iff.rfl) xz (hs_exact_undo reflect zero live unit ab ax)⟩

/-- The domain of inversion is read from the action itself. This
    does not require a global action on an assumed scalar axis. -/
theorem hs_exact_active (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (zero : Origin Q o) (live : ¬ Origin Q e)
    (unit : ∀ x y, am_mul Q e o e x y ↔ SameRow Q x y)
    (a : X) (nz : ¬ SameRow Q a o) (act : ∃ x y, am_mul Q e o a x y) :
    ∃ b, ¬ SameRow Q b o ∧ ls_inverse Q e a b ∧
      am_mul Q e o a b e ∧ am_mul Q e o b a e ∧
      (∀ t, ac_recip Q e o a t ↔ SameRow Q t b) ∧
      (∀ t, am_mul Q e o t a e ↔ SameRow Q t b) ∧
      (∀ x z, (∃ y, am_mul Q e o a x y ∧ am_mul Q e o b y z) ↔ SameRow Q x z) ∧
      ∀ x z, (∃ y, am_mul Q e o b x y ∧ am_mul Q e o a y z) ↔ SameRow Q x z := by
  obtain ⟨_,_,h⟩ := act
  obtain ⟨H,J,p,ea,_⟩ := h.resolve_left (fun r => nz r.1)
  obtain ⟨b,be⟩ := p.1.2.1 e
  have ab : am_mul Q e o a b e := .inr ⟨H,J,p,ea,be⟩
  obtain ⟨_,inv,ba⟩ := hs_exact_reciprocal reflect zero live ab
  have nb := (hs_exact_reciprocal reflect zero live ba).1
  refine ⟨b,nb,inv,ab,ba,?_,?_,hs_exact_roundtrip reflect zero live unit ab,
    hs_exact_roundtrip reflect zero live unit ba⟩
  · intro t
    exact ⟨fun r => hs_exact_cancel_input reflect unit nz (r.resolve_left (fun s => nz s.1)) ab,
      fun tb => .inr (hs_exact_input (fun k => (tb k).symm) ab)⟩
  intro t
  exact ⟨fun ta => hs_exact_cancel_input reflect unit nz
      (hs_exact_reciprocal reflect zero live ta).2.2 ab,
    fun tb => hs_exact_alias (fun k => (tb k).symm) (fun _ => Iff.rfl) ba⟩

/-- Use only the original and returned graphs, exact comparison
    on all slots, and invariance of readings under paired movements.
    The inverse itself and both round trips are conclusions. -/
theorem hs_exact_invert (F G : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : G o o = F o o)
    (agree : ∀ i j z, hs_scale_table (Links (fun x y t => F x y = t)) (F o o) o c
      (fun x y t => F x y = t) i j z ↔ G i j = z)
    (keep : ∀ H J, pmv_pair (Links (fun i j t => F i j = t)) H J →
      ∀ x y u v, H x u → J y v → G u v = F x y) :
    let Q := Links (fun i j t => F i j = t)
    let e := F o o
    (∀ H J, pmv_pair Q H J → sc_pair Q H J) ∧
    ∀ a, ¬ SameRow Q a o → (∃ x y, am_mul Q e o a x y) →
    ∃ b, ¬ SameRow Q b o ∧ ls_inverse Q e a b ∧
      am_mul Q e o a b e ∧ am_mul Q e o b a e ∧
      (∀ t, ac_recip Q e o a t ↔ SameRow Q t b) ∧
      (∀ t, am_mul Q e o t a e ↔ SameRow Q t b) ∧
      (∀ x z, (∃ y, am_mul Q e o a x y ∧ am_mul Q e o b y z) ↔ SameRow Q x z) ∧
      ∀ x z, (∃ y, am_mul Q e o b x y ∧ am_mul Q e o a y z) ↔ SameRow Q x z := by
  intro Q e
  obtain ⟨_,same,_,_,zero,live,_,rows,_⟩ := hs_exact_whole F G o c left right many next agree
  have reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J := by
    intro H J p
    refine hs_exact_reflection (K := fun i j t => F i j = t) ?_ p
    intro A B r x y a b h j t
    have eq := (same a b).symm.trans (keep A B r x y a b h j)
    exact ⟨fun m => eq.symm.trans m,fun m => eq.trans m⟩
  exact ⟨reflect,hs_exact_active reflect zero live rows⟩

#print axioms hs_exact_reflection
#print axioms hs_exact_reverse
#print axioms hs_exact_cancel_input
#print axioms hs_exact_reciprocal
#print axioms hs_exact_undo
#print axioms hs_exact_roundtrip
#print axioms hs_exact_active
#print axioms hs_exact_invert
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
