import thermal.ReturnCeiling
/-! Finite observations may name the same point several times.
    No decision about equality of two arbitrary input points is required. -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth

variable {S T : X → Prop}

/-- Induction over finite insertions, up to having the same members. -/
def Batch (S : X → Prop) :=
  ∃ U : X → Prop, (∀ P : (X → Prop) → Prop, P (fun _ => False) →
    (∀ A a, P A → P (fun b => A b ∨ b=a)) → P U) ∧ ∀ x, S x ↔ U x

theorem enumerated (h : Growth.Listed S) : Batch S := by
  obtain ⟨U,fu,eq⟩ := h
  exact ⟨U,fun P init step => fu P init (fun A a ih _ => step A a ih),eq⟩

theorem single (a : X) : Batch (fun x => x=a) :=
  ⟨fun b => False ∨ b=a,fun _ init step => step _ a init,
    fun _ => ⟨Or.inr,fun v => v.elim False.elim id⟩⟩

theorem insert (a : X) (fs : Batch S) : Batch (fun x => S x ∨ x=a) := by
  obtain ⟨U,fu,h⟩ := fs
  exact ⟨fun b => U b ∨ b=a,fun P init step => step U a (fu P init step),fun x => or_congr (h x) Iff.rfl⟩

theorem reindex (fs : Batch S) (eq : ∀ x, T x ↔ S x) : Batch T := by
  obtain ⟨U,fu,h⟩ := fs
  exact ⟨U,fu,fun x => (eq x).trans (h x)⟩

theorem gather (R : X → X → Prop) (fs : Batch S) (ft : Batch T)
    (one : ∀ x, ∀ B : X → Prop, Batch B → Batch (fun z => B z ∨ R x z)) :
    Batch (fun z => T z ∨ ∃ x, S x ∧ R x z) := by
  obtain ⟨U,fu,h⟩ := fs
  have all : Batch (fun z => T z ∨ ∃ x, U x ∧ R x z) := by
    refine fu (fun V => Batch (fun z => T z ∨ ∃ x, V x ∧ R x z)) ?_ ?_
    · apply reindex ft
      intro z
      exact ⟨fun v => v.elim id (fun g => g.elim fun _ c => c.1.elim),Or.inl⟩
    intro V a ih
    apply reindex (one a _ ih)
    intro z
    constructor
    · rintro (tz|⟨x,vx|rfl,r⟩)
      · exact .inl (.inl tz)
      · exact .inl (.inr ⟨x,vx,r⟩)
      exact .inr r
    rintro ((tz|⟨x,vx,r⟩)|r)
    · exact .inl tz
    · exact .inr ⟨x,.inl vx,r⟩
    exact .inr ⟨a,.inr rfl,r⟩
  apply reindex all
  intro z
  constructor
  · rintro (tz|⟨x,sx,r⟩)
    · exact .inl tz
    exact .inr ⟨x,(h x).mp sx,r⟩
  rintro (tz|⟨x,ux,r⟩)
  · exact .inl tz
  exact .inr ⟨x,(h x).mpr ux,r⟩

theorem search (fin : (∀ P : (X → Prop) → Prop, P (fun _ => False) →
    (∀ A a, P A → P (fun b => A b ∨ b=a)) → P S)) (P : X → Prop) (test : ∀ x, S x → P x ∨ ¬ P x) :
    (∃ x, S x ∧ P x) ∨ ∀ x, S x → ¬ P x := by
  refine fin (fun T => (∀ x, T x → P x ∨ ¬ P x) →
    (∃ x, T x ∧ P x) ∨ ∀ x, T x → ¬ P x)
    (fun _ => .inr (fun _ f => False.elim f)) ?_ test
  intro T a ih split
  rcases split a (.inr rfl) with pa|na
  · exact .inl ⟨a,.inr rfl,pa⟩
  rcases ih (fun x g => split x (.inl g)) with ⟨x,g,p⟩|none
  · exact .inl ⟨x,.inl g,p⟩
  exact .inr fun x g => g.elim (none x) (fun eq => eq.symm ▸ na)

theorem no_cycle {S : X → Prop} (finite : (∀ P : (X → Prop) → Prop, P (fun _ => False) →
    (∀ A a, P A → P (fun b => A b ∨ b=a)) → P S))
    (R : X → X → Prop) (ir : ∀ x, ¬ R x x)
    (tr : ∀ x y z, R x y → R y z → R x z) :
    (∃ x, S x) → ¬ (∀ x, S x → ∃ y, S y ∧ R x y) := by
  refine finite (fun T => (∃ x, T x) → ¬ (∀ x, T x → ∃ y, T y ∧ R x y)) ?_ ?_
  · rintro ⟨_,bad⟩
    exact bad.elim
  intro T a ih _ next
  obtain ⟨b,hb,ab⟩ := next a (.inr rfl)
  have tb : T b := hb.resolve_right (fun eq => ir _ (eq ▸ ab))
  apply ih ⟨b,tb⟩
  intro x tx
  obtain ⟨y,hy,xy⟩ := next x (.inl tx)
  rcases hy with ty|rfl
  · exact ⟨y,ty,xy⟩
  exact ⟨b,tb,tr _ _ _ xy ab⟩


#print axioms Batch
#print axioms enumerated
#print axioms single
#print axioms insert
#print axioms reindex
#print axioms gather
#print axioms search
#print axioms no_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
