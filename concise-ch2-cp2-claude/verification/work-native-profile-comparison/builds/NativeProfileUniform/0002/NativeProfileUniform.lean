import NativeProfileSequence
import NativeProfileOnto
import NativeProfileDrawn

/-! The only stream assembly used below is for a given list of
point codes with uniquely determined outputs. Every finite prefix
exists. A family of all prefixes, if supplied, suffices. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
variable {X Y Z : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {S : Z → Z → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y} {j k m : Z}
variable {t s : GaussianTerm}


def Prefix (Q : X → X → Prop) (e f i : X) (C : Nat → GaussianCode)
    (n : Nat) (U : Nat → X) := ∀ r, r < n → PointEncoded Q e f i (C r) (U r)

def Uniform (Q : X → X → Prop) (e f i : X) :=
  ∀ C : Nat → GaussianCode, (∀ n, ∃ x, PointEncoded Q e f i (C n) x) →
    ∃ U : Nat → X, ∀ n, PointEncoded Q e f i (C n) (U n)

theorem prefixes {C : Nat → GaussianCode}
    (ok : ∀ n, ∃ x, PointEncoded Q e f i (C n) x) (n : Nat) :
    ∃ U, Prefix Q e f i C n U :=
  finite_witnesses (fun r x => PointEncoded Q e f i (C r) x) ok n

theorem Prefix.agree {C : Nat → GaussianCode} {U V : Nat → X} {n m r : Nat}
    (u : Prefix Q e f i C n U) (v : Prefix Q e f i C m V)
    (h : Three Q e f i) (rn : r < n) (rm : r < m) : U r=V r :=
  h.code_unique (u r rn) (v r rm)

theorem Prefix.extend {C : Nat → GaussianCode} {U : Nat → X} {n m : Nat}
    (u : Prefix Q e f i C n U) (h : Three Q e f i)
    (ok : ∀ r, ∃ x, PointEncoded Q e f i (C r) x) (le : n ≤ m) :
    ∃ V, Prefix Q e f i C m V ∧ ∀ r, r < n → U r=V r := by
  obtain ⟨V,v⟩ := prefixes ok m
  exact ⟨V,v,fun _ lt => u.agree v h lt (Nat.lt_of_lt_of_le lt le)⟩

theorem uniform_iff : Uniform Q e f i ↔
    ∀ C : Nat → GaussianCode, (∀ n, ∃ U, Prefix Q e f i C n U) →
      ∃ F : Nat → Nat → X, ∀ n, Prefix Q e f i C n (F n) := by
  constructor
  · intro d C pre
    have ok (n : Nat) : ∃ x, PointEncoded Q e f i (C n) x := by
      obtain ⟨U,u⟩ := pre n.succ
      exact ⟨_,u n (Nat.lt_succ_self n)⟩
    obtain ⟨U,u⟩ := d C ok
    exact ⟨fun _ => U,fun _ r _ => u r⟩
  · intro pick C ok
    obtain ⟨F,fam⟩ := pick C (prefixes ok)
    exact ⟨fun n => F n.succ n,fun n => fam n.succ n (Nat.lt_succ_self n)⟩

theorem Covers.codes (d : Covers Q e f i R a b c) (h : Three Q e f i)
    (k : Three R a b c) {z : GaussianCode} (enc : PointEncoded R a b c z p) :
    ∃ x, PointEncoded Q e f i z x ∧ Link Q e f i R a b c x p := by
  obtain ⟨t,_,draw⟩ := id enc
  obtain ⟨x,_,l⟩ := d.preimage h k t draw
  exact ⟨x,(d.encoded h k l z).mpr enc,l⟩

theorem Covers.pull (d : Covers Q e f i R a b c) (h : Three Q e f i)
    (k : Three R a b c) (uni : Uniform Q e f i) {V : Nat → Y}
    (fast : PointRapid R a b c V) :
    ∃ U, PointRapid Q e f i U ∧ ∀ n, Link Q e f i R a b c (U n) (V n) := by
  obtain ⟨C,enc,_⟩ := id fast
  have finite (n : Nat) := d.codes h k (enc n)
  obtain ⟨U,u⟩ := uni C (fun n => (finite n).imp fun _ w => w.1)
  have link (n : Nat) : Link Q e f i R a b c (U n) (V n) := by
    obtain ⟨_,hx,m⟩ := finite n
    exact h.code_unique hx (u n) ▸ m
  exact ⟨U,(d.rapid h k link).mpr fast,link⟩

theorem Covers.upgrade (d : Covers Q e f i R a b c) (h : Three Q e f i)
    (k : Three R a b c) (uni : Uniform Q e f i) : SameTable Q e f i R a b c := by
  refine ⟨d,(d.arrivals_iff h k).mp ?_⟩
  rintro p _ ⟨V,hv⟩
  obtain ⟨U,fr,m⟩ := d.pull h k uni hv.1
  obtain ⟨x,tend⟩ := h.point.limits.finish fr
  exact ⟨x,d.limits h k m ⟨fr,tend⟩ hv⟩

#print axioms uniform_iff
#print axioms Covers.pull
#print axioms Covers.upgrade
end Concise.NativeIncidenceDiagram.LocalBook.Profile
