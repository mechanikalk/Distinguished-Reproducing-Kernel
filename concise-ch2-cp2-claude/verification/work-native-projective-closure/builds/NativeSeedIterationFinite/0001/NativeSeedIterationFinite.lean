import NativeSeedIteration

/-! Two facts about a finite predicate, phrased by adjoining a fresh
element. An injective total relation on its elements hits every element.
A symmetric partial matching admits two colours. No list, numerical
cardinality or choice of representatives enters either argument. -/
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
variable {X : Type} {S : X → Prop} {x y : X}

def FiniteSites (S : X → Prop) :=
  ∀ P : (X → Prop) → Prop, P (fun _ => False) →
    (∀ T a, P T → ¬ T a → P (fun b => T b ∨ b=a)) → P S

namespace FiniteSites

theorem empty : FiniteSites (fun _ : X => False) := fun _ v _ => v

theorem insert (fin : FiniteSites S) (fresh : ¬ S x) :
    FiniteSites (fun b => S b ∨ b=x) :=
  fun P v step => step S x (fin P v step) fresh

theorem induction (fin : FiniteSites S) (P : (X → Prop) → Prop) (init : P (fun _ => False))
    (add : ∀ T a, FiniteSites T → P T → ¬ T a → P (fun b => T b ∨ b=a)) : P S :=
  (fin (fun T => FiniteSites T ∧ P T) ⟨empty,init⟩
    (fun T a prev fresh => ⟨prev.1.insert fresh,add T a prev.1 prev.2 fresh⟩)).2

theorem find (fin : FiniteSites S) (P : X → Prop) (test : ∀ x, S x → P x ∨ ¬ P x) :
    (∃ x, S x ∧ P x) ∨ ∀ x, S x → ¬ P x := by
  refine fin (fun T => (∀ x, T x → P x ∨ ¬ P x) →
    (∃ x, T x ∧ P x) ∨ ∀ x, T x → ¬ P x)
    (fun _ => .inr (fun _ f => False.elim f)) ?_ test
  intro T a ih _ split
  rcases split a (.inr rfl) with pa|na
  · exact .inl ⟨a,.inr rfl,pa⟩
  rcases ih (fun x g => split x (.inl g)) with ⟨x,g,p⟩|none
  · exact .inl ⟨x,.inl g,p⟩
  exact .inr fun x g => g.elim (none x) (fun eq => eq.symm ▸ na)

theorem onto (fin : FiniteSites S) (R : X → X → Prop)
    (total : ∀ x, S x → ∃ y, S y ∧ R x y)
    (inj : ∀ x y z, S x → S y → R x z → R y z → x=y) :
    ∀ y, S y → ∃ x, S x ∧ R x y := by
  refine fin (fun T => ∀ R : X → X → Prop, (∀ x, T x → ∃ y, T y ∧ R x y) →
    (∀ x y z, T x → T y → R x z → R y z → x=y) → ∀ y, T y → ∃ x, T x ∧ R x y)
    (fun _ _ _ _ g => False.elim g) ?_ R total inj
  intro T a ih fresh F ex unique
  obtain ⟨b,hb,ab⟩ := ex a (.inr rfl)
  let G := fun x y => (F x y ∧ y≠b) ∨ (y=b ∧ F x a)
  have old : ∀ x, T x → ∃ y, T y ∧ G x y := by
    intro x hx
    obtain ⟨y,hy,g⟩ := ex x (.inl hx)
    have nb : y≠b := fun eq => fresh (unique _ _ _ (.inl hx) (.inr rfl) (eq ▸ g) ab ▸ hx)
    rcases hy with h|rfl
    · exact ⟨y,h,.inl ⟨g,nb⟩⟩
    · exact ⟨b,hb.resolve_right (Ne.symm nb),.inr ⟨rfl,g⟩⟩
  have back : ∀ y, T y → ∃ x, T x ∧ G x y := by
    apply ih G old
    rintro x y z hx hy (⟨u,n⟩|⟨e,u⟩) (⟨v,m⟩|⟨d,v⟩)
    · exact unique _ _ _ (.inl hx) (.inl hy) u v
    · exact False.elim (n d)
    · exact False.elim (m e)
    · exact unique _ _ _ (.inl hx) (.inl hy) u v
  rintro y (hy|rfl)
  · obtain ⟨x,hx,g⟩ := back y hy
    rcases g with ⟨r,_⟩|⟨eq,_⟩
    · exact ⟨x,.inl hx,r⟩
    · exact ⟨a,.inr rfl,eq.symm ▸ ab⟩
  · rcases hb with hb|rfl
    · obtain ⟨x,hx,g⟩ := back b hb
      exact ⟨x,.inl hx,(g.resolve_left (fun bad => bad.2 rfl)).2⟩
    · exact ⟨_,.inr rfl,ab⟩

def Colours (S : X → Prop) (E : X → X → Prop) (C : X → Prop) :=
  (∀ x, S x → C x ∨ ¬ C x) ∧
  ∀ x y, S x → S y → E x y → (C x ↔ ¬ C y)

theorem colour (fin : FiniteSites S) (E : X → X → Prop)
    (test : ∀ x y, S x → S y → E x y ∨ ¬ E x y)
    (reverse : ∀ x y, E x y → E y x)
    (strict : ∀ x, ¬ E x x)
    (single : ∀ x y z, E x y → E x z → y=z) : ∃ C, Colours S E C := by
  refine fin.induction (fun T => (∀ x y, T x → T y → E x y ∨ ¬ E x y) →
    ∃ C, Colours T E C) (fun _ =>
    ⟨fun _ => False,fun _ f => False.elim f,fun _ _ f => False.elim f⟩) ?_ test
  intro T a small ih fresh split
  obtain ⟨C,decideC,colourC⟩ := ih (fun _ _ g k => split _ _ (.inl g) (.inl k))
  have flag : ∃ P : Prop, (P ∨ ¬ P) ∧ ∀ y, T y → E a y → (P ↔ ¬ C y) := by
    rcases small.find (E a) (fun _ g => split _ _ (.inr rfl) (.inl g)) with ⟨y,g,k⟩|none
    · refine ⟨¬ C y,(decideC y g).elim (fun c => .inr (fun n => n c)) Or.inl,?_⟩
      intro z _ hz
      obtain rfl := single a y z k hz
      exact Iff.rfl
    · exact ⟨True,.inl trivial,fun y g k => False.elim (none y g k)⟩
  obtain ⟨P,decideP,edgeP⟩ := flag
  let D := fun y => (T y ∧ C y) ∨ (y=a ∧ P)
  have atOld (y : X) (g : T y) : D y ↔ C y :=
    ⟨fun d => d.elim And.right (fun j => False.elim (fresh (j.1 ▸ g))),fun c => .inl ⟨g,c⟩⟩
  have atNew : D a ↔ P :=
    ⟨fun d => (d.resolve_left (fun k => fresh k.1)).2,fun p => .inr ⟨rfl,p⟩⟩
  have next (y : X) (g : T y) (k : E a y) : D a ↔ ¬ D y :=
    atNew.trans ((edgeP y g k).trans (not_congr (atOld y g).symm))
  refine ⟨D,?_,?_⟩
  · rintro y (g|rfl)
    · exact (decideC _ g).imp (atOld _ g).mpr (not_congr (atOld _ g)).mpr
    · exact decideP.imp atNew.mpr (not_congr atNew).mpr
  · rintro x y (g|rfl) (j|rfl) k
    · exact (atOld x g).trans ((colourC x y g j k).trans (not_congr (atOld y j).symm))
    · have n := next _ g (reverse _ _ k)
      exact ⟨fun p q => n.mp q p,fun u => (decideC _ g).elim
        (atOld _ g).mpr (fun v => False.elim (u (n.mpr ((not_congr (atOld _ g)).mpr v))))⟩
    · exact next _ j k
    · exact False.elim (strict _ k)

#print axioms empty
#print axioms insert
#print axioms induction
#print axioms find
#print axioms onto
#print axioms Colours
#print axioms colour
end FiniteSites
#print axioms FiniteSites
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
