import RHReenter

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

/- Three names suffice to separate the reading law from reconstruction.
   The only contacts are (e,e), (e,f) and (f,e). The table returns o on
   contact and e otherwise. Both observations use that same table. -/
def SmallName := Sum Bool Unit
def smallO : SmallName := Sum.inl false
def smallE : SmallName := Sum.inl true
def smallF : SmallName := Sum.inr ()

def SmallQ (x y : SmallName) : Prop :=
  let live := Sum.rec (motive := fun _ => Prop)
    (fun b => Bool.rec (motive := fun _ => Prop) False True b) (fun _ => True) y
  let unit := Sum.rec (motive := fun _ => Prop)
    (fun b => Bool.rec (motive := fun _ => Prop) False True b) (fun _ => False) y
  Sum.rec (motive := fun _ => Prop)
    (fun b => Bool.rec (motive := fun _ => Prop) False live b) (fun _ => unit) x

def SmallK (x y z : SmallName) : Prop :=
  (SmallQ x y ∧ z = smallO) ∨ (¬ SmallQ x y ∧ z = smallE)

variable {a b k o x y : SmallName}

theorem small_cases (x : SmallName) : x = smallO ∨ x = smallE ∨ x = smallF := by
  cases x with
  | inl b =>
    cases b
    · exact .inl rfl
    exact .inr (.inl rfl)
  | inr _ => exact .inr (.inr rfl)

theorem small_origin : Origin SmallQ smallO := fun _ h => h

theorem small_unique (h : Origin SmallQ o) : o = smallO := by
  rcases small_cases o with rfl|rfl|rfl
  · rfl
  · exact (h smallE True.intro).elim
  exact (h smallE True.intro).elim

theorem small_rows (h : SameRow SmallQ x y) : x = y := by
  rcases small_cases x with rfl|rfl|rfl <;> rcases small_cases y with rfl|rfl|rfl <;>
    first | rfl
          | exact False.elim ((h smallE).mp True.intro)
          | exact False.elim ((h smallE).mpr True.intro)
          | exact False.elim ((h smallF).mp True.intro)
          | exact False.elim ((h smallF).mpr True.intro)

theorem small_radial (h : Aligned SmallQ x y) (hx : SmallQ x smallE)
    (hy : SmallQ y smallE) : x = y := by
  obtain ⟨z,hz,row⟩ := h
  have eq := small_rows row
  subst z
  exact hz.resolve_right (fun n => n ⟨smallE,hx,hy⟩)

theorem small_axis : Aligned SmallQ smallE a ↔ a = smallO ∨ a = smallE := by
  constructor
  · intro ha
    rcases small_cases a with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
    exact .inr (small_radial ha True.intro True.intro).symm
  rintro (rfl|rfl)
  · exact ⟨smallO,.inr (fun h => h.elim (fun _ pair => pair.2)),am_refl⟩
  exact ⟨smallE,.inl rfl,am_refl⟩

/-- The two nonzero axes separate all three points. -/
theorem small_fixed {H : SmallName → SmallName → Prop}
    (m : LineMotion SmallQ H) (h : H x y) : x = y := by
  have fe : smallF ≠ smallE := by
    intro eq
    have q : SmallQ smallE smallE := True.intro
    rw [← eq] at q
    exact q
  have fixed : ∀ u v, (∀ k, Aligned SmallQ k u ↔ Aligned SmallQ k v) →
      u = smallO → v = smallO := by
    rintro u v same rfl
    rcases small_axis.mp ((same smallE).mp (small_axis.mpr (.inl rfl))) with eq|eq
    · exact eq
    subst v
    have fo : Aligned SmallQ smallF smallO :=
      ⟨smallO,.inr (fun h => h.elim (fun _ pair => pair.2)),am_refl⟩
    exact (fe (small_radial ((same smallF).mp fo) True.intro True.intro)).elim
  have p := m.2.2 h
  have q := fixed x y p
  have r := fixed y x (fun k => (p k).symm)
  rcases small_cases x with rfl|rfl|rfl <;> rcases small_cases y with rfl|rfl|rfl <;>
    first | rfl | exact (q rfl).symm | exact r rfl
          | exact small_radial ((p _).mp ⟨_,.inl rfl,am_refl⟩) True.intro True.intro

theorem small_no_datum : ¬ Concise.ContactInput.datum SmallQ := by
  intro h
  obtain ⟨e,_,i,_,_,_,root,_⟩ := forced_turns h
  obtain ⟨_,⟨_,_,n,_,_,_,ne,_,_,pair,en,_⟩,_⟩ := (root i).mpr (.inl rfl)
  have eq := small_fixed pair.1 en
  subst n
  exact ne am_refl

/-- The rows are nested. Their union is an intrinsic sum with x + x = x. -/
theorem small_double (a : SmallName) : IntrinsicSum SmallQ a a a := by
  have empty : ∀ u v, SmallQ smallO v → SmallQ u v := fun _ _ h => False.elim h
  have full : ∀ u v, SmallQ u v → SmallQ smallE v := by
    intro u v
    rcases small_cases u with rfl|rfl|rfl <;> rcases small_cases v with rfl|rfl|rfl <;>
      first | exact fun h => h | exact fun _ => True.intro
  have nested : ∀ u v, (∀ t, SmallQ u t → SmallQ v t) ∨
      (∀ t, SmallQ v t → SmallQ u t) := by
    intro u v
    rcases small_cases u with rfl|rfl|rfl
    · exact .inl (empty v)
    · exact .inr (full v)
    rcases small_cases v with rfl|rfl|rfl
    · exact .inr (empty _)
    · exact .inl (full _)
    exact .inl (fun _ h => h)
  refine ⟨fun u v z => ∀ t, SmallQ z t ↔ SmallQ u t ∨ SmallQ v t,⟨?_,?_,?_⟩,?_⟩
  · intro u v
    rcases nested u v with p|p
    · exact ⟨v,fun t => ⟨Or.inr,fun h => h.elim (p t) (fun q => q)⟩⟩
    exact ⟨u,fun t => ⟨Or.inl,fun h => h.elim (fun q => q) (p t)⟩⟩
  · intro j zero u
    exact ⟨fun t => ⟨Or.inr,fun h => h.resolve_left (zero t)⟩,
      fun t => ⟨Or.inl,fun h => h.resolve_right (zero t)⟩⟩
  · intro k u v c d z w _ uv cd sum other t rt
    apply (sum t).trans
    refine Iff.trans ?_ (other t).symm
    exact ⟨fun h => h.elim (fun p => .inl ((uv t rt).mp p)) (fun p => .inr ((cd t rt).mp p)),
      fun h => h.elim (fun p => .inl ((uv t rt).mpr p)) (fun p => .inr ((cd t rt).mpr p))⟩
  exact fun _ => ⟨Or.inl,fun h => h.elim (fun p => p) (fun p => p)⟩

theorem small_value : ap_value SmallQ smallE smallO x y a ↔
    Aligned SmallQ smallE a ∧ (SmallQ x y ↔ SmallQ a smallE) := by
  refine ⟨fun h => ⟨h.1,h.2 am_one_left⟩,?_⟩
  rintro ⟨ax,test⟩
  refine ⟨ax,?_⟩
  intro t u move
  rcases move with ⟨to',uo⟩|⟨_,_,pair,et,yu⟩
  · have eq := small_rows to'
    have eq' := small_rows uo
    subst t
    subst u
    rcases small_cases x with rfl|rfl|rfl <;> rcases small_cases a with rfl|rfl|rfl <;>
      exact ⟨fun h => h,fun h => h⟩
  have eq := small_fixed pair.1 et
  have eq' := small_fixed pair.1 yu
  subst t
  subst u
  exact test

theorem small_row : ConstantRow SmallK smallO smallE :=
  fun y => .inr ⟨small_origin y,rfl⟩

theorem small_bit (h : SmallK x y k) : SmallQ x y ↔ k = smallO := by
  rcases h with ⟨q,rfl⟩|⟨n,rfl⟩
  · exact ⟨fun _ => rfl,fun _ => q⟩
  refine ⟨fun h => (n h).elim,?_⟩
  intro eq
  have q : SmallQ smallE smallE := True.intro
  rw [eq] at q
  exact False.elim q

theorem small_links : Equivalent SmallQ (Links SmallK) := by
  have edge : ∀ u v, KernelEdges SmallK u v → SmallQ u v := by
    rintro u v ⟨z,w,h,row⟩
    apply (small_bit h).mpr
    have zero : Origin SmallQ z := by
      intro t q
      have eq := (small_bit (row t)).mp q
      have no := (small_bit (row smallO)).mpr eq
      rcases small_cases z with rfl|rfl|rfl <;> exact no
    exact small_unique zero
  intro u v
  refine ⟨fun h => .inl ⟨smallO,smallE,.inl ⟨h,rfl⟩,small_row⟩,?_⟩
  rintro (p|p)
  · exact edge _ _ p
  have h := edge _ _ p
  rcases small_cases u with rfl|rfl|rfl <;> rcases small_cases v with rfl|rfl|rfl <;> exact h

theorem small_reads {A : SmallName → SmallName → SmallName → Prop}
    (total : ∀ x y, ∃ w, A x y w) (o : SmallName) (zero : Origin SmallQ o) :
    ProbeLaws SmallQ smallE o A SmallK := by
  have eq := small_unique zero
  subst o
  intro x y
  have dec : SmallQ x y ∨ ¬ SmallQ x y := by
    rcases small_cases x with rfl|rfl|rfl <;> rcases small_cases y with rfl|rfl|rfl <;>
      first | exact .inl True.intro | exact .inr (fun p => p)
  have read : ∃ a k, ap_value SmallQ smallE smallO x y a ∧ SmallK x y k := by
    rcases dec with p|p
    · exact ⟨smallE,smallO,small_value.mpr ⟨small_axis.mpr (.inr rfl),
        ⟨fun _ => True.intro,fun _ => p⟩⟩,.inl ⟨p,rfl⟩⟩
    exact ⟨smallO,smallE,small_value.mpr ⟨small_axis.mpr (.inl rfl),
      ⟨fun h => p h,fun h => False.elim h⟩⟩,.inr ⟨p,rfl⟩⟩
  obtain ⟨a,k,value,bit⟩ := read
  obtain ⟨w,hit⟩ := total x y
  refine ⟨a,x,w,k,w,k,value,small_double x,hit,bit,hit,bit,?_⟩
  intro b
  constructor
  · rintro ⟨u,v,_,_,_,bit',_,_,value'⟩
    have same := (small_bit bit').trans (small_bit bit).symm
    have key := (small_value.mp value').2.symm.trans (same.trans (small_value.mp value).2)
    rcases small_axis.mp value'.1 with rfl|rfl <;> rcases small_axis.mp value.1 with rfl|rfl <;>
      first | rfl | exact False.elim (key.mp True.intro) | exact False.elim (key.mpr True.intro)
  rintro rfl
  exact ⟨x,y,x,small_double x,hit,bit,hit,bit,value⟩

theorem small_total (x y : SmallName) : ∃ k, SmallK x y k := by
  rcases small_cases x with rfl|rfl|rfl <;> rcases small_cases y with rfl|rfl|rfl <;>
    first | exact ⟨smallO,.inl ⟨True.intro,rfl⟩⟩ | exact ⟨smallE,.inr ⟨fun h => h,rfl⟩⟩

theorem small_laws (o : SmallName) (zero : Origin SmallQ o) :
    ProbeLaws SmallQ smallE o SmallK SmallK := small_reads small_total o zero

/-- Deleting only the reconstructed entry permits a nonempty table with
    an origin, a constant row and exact decoding, yet no contact datum. -/
theorem small_counterexample :
    Origin SmallQ smallO ∧ Equivalent SmallQ (Links SmallK) ∧
    ConstantRow SmallK smallO smallE ∧
    (∀ o, Origin SmallQ o → ProbeLaws SmallQ smallE o SmallK SmallK) ∧
    ¬ hs_rebuild SmallK smallO smallO smallE ∧ ¬ Concise.ContactInput.datum SmallQ :=
  ⟨small_origin,small_links,small_row,small_laws,
   fun hit => small_no_datum (probe_recover ⟨.inl ⟨small_links,smallO,small_row,hit⟩,small_laws⟩),
   small_no_datum⟩

#print axioms SmallName
#print axioms smallO
#print axioms smallE
#print axioms smallF
#print axioms SmallQ
#print axioms SmallK
#print axioms small_cases
#print axioms small_origin
#print axioms small_unique
#print axioms small_rows
#print axioms small_radial
#print axioms small_axis
#print axioms small_fixed
#print axioms small_no_datum
#print axioms small_double
#print axioms small_value
#print axioms small_row
#print axioms small_bit
#print axioms small_links
#print axioms small_reads
#print axioms small_total
#print axioms small_laws
#print axioms small_counterexample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
