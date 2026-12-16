/- Two distinguishable presentations of one quotient element.
   This file uses only Lean's default Init environment. -/
set_option autoImplicit false
namespace Concise.Swap
universe u v w

def Ext : Prop :=
  ∀ {X : Sort u} {Y : X → Sort v} (f g : ∀ x, Y x), (∀ x, f x = g x) → f = g

variable {A : Sort w} {r : A → A → Prop} {a b : A}

/-- Every coordinate agrees along the given relation. -/
def Stable {X : Sort u} {Y : X → Sort v} (r : A → A → Prop)
    (M : A → ∀ x, Y x) : Prop :=
  ∀ i j, r i j → ∀ x, M i x = M j x

/-- Does coordinate agreement force equality of the corresponding rows? -/
def Rows (r : A → A → Prop) (a b : A) : Prop :=
  ∀ {X : Sort u} {Y : X → Sort v} (M : A → ∀ x, Y x), Stable r M → M a = M b

theorem extRows (ab : r a b) (e : Ext.{u,v}) : Rows.{u,v,w} r a b :=
  fun {_} {_} _ h => e _ _ (h a b ab)

/-- Construct a table switching between any two pointwise equal sections. -/
theorem rowsExt (pick : A → Bool) (ha : pick a = false) (hb : pick b = true)
    (h : Rows.{u,v,w} r a b) : Ext.{u,v} := by
  intro X Y f g same
  let M (i : A) (x : X) : Y x := Bool.rec (f x) (g x) (pick i)
  have agree : Stable r M := by
    intro i j _ x
    unfold M
    cases pick i <;> cases pick j
    · rfl
    · exact same x
    · exact (same x).symm
    · rfl
  have eq := h M agree
  unfold M at eq
  rw [ha, hb] at eq
  exact eq

/-- An equivalence using no quotient primitives. -/
theorem rowsIff (ab : r a b) (pick : A → Bool) (ha : pick a = false)
    (hb : pick b = true) : Rows.{u,v,w} r a b ↔ Ext.{u,v} :=
  ⟨rowsExt pick ha hb, extRows ab⟩

/-- Lift one coordinate at a time. Compatibility is pointwise. -/
def assemble {X : Sort u} {Y : X → Sort v}
    (M : A → ∀ x, Y x) (h : Stable r M) (q : Quot r) (x : X) : Y x :=
  Quot.lift (fun i => M i x) (fun i j s => h i j s x) q

theorem classRows (e : Quot.mk r a = Quot.mk r b) : Rows.{u,v,w} r a b :=
  fun {_} {_} M h => congrArg (assemble M h) e

/-- The representative type may have any universe. No assumption r a b
    or extensionality principle occurs in this implication. -/
theorem classExt (pick : A → Bool) (ha : pick a = false) (hb : pick b = true)
    (e : Quot.mk r a = Quot.mk r b) : Ext.{u,v} :=
  rowsExt pick ha hb (classRows e)

/-- Without extensionality, quotient-equal names agree on all Boolean probes. -/
theorem sameBits (no : ¬ Ext.{u,v}) (e : Quot.mk r a = Quot.mk r b) (pick : A → Bool) :
    pick a = pick b := by
  cases ha : pick a <;> cases hb : pick b
  · rfl
  · exact False.elim (no (classExt pick ha hb e))
  · exact False.elim (no (classExt pick hb ha e.symm))
  · rfl

theorem noCollapse [DecidableEq A] (no : ¬ Ext.{u,v})
    (e : Quot.mk r a = Quot.mk r b) : a = b := by
  have same := sameBits no e (fun x => decide (x = b))
  exact of_decide_eq_true (same.trans (decide_eq_true rfl))

/-- All permutation witnesses below use the same relation as the
    historical multiset helper statements. -/
def Swap : Prop :=
  Quot.mk (List.isSetoid Bool).r [false,true] = Quot.mk (List.isSetoid Bool).r [true,false]

def Prefixed : Prop :=
  Quot.mk (List.isSetoid Bool).r [true,false,true] =
    Quot.mk (List.isSetoid Bool).r [true,true,false]

theorem swapExt (s : Swap) : Ext.{u,v} :=
  classExt (r := (List.isSetoid Bool).r) (a := [false,true]) (b := [true,false])
    (fun l => l.headD false) rfl rfl s

theorem prefixedExt (s : Prefixed) : Ext.{u,v} :=
  classExt (r := (List.isSetoid Bool).r) (a := [true,false,true]) (b := [true,true,false])
    (fun l => l.tail.headD false) rfl rfl s

theorem permRowsIff :
    Rows.{u,v,1} (List.isSetoid Bool).r [false,true] [true,false] ↔ Ext.{u,v} :=
  rowsIff (List.Perm.swap true false []) (fun l => l.headD false) rfl rfl

end Concise.Swap
