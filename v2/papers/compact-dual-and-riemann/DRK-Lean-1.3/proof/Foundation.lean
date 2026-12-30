import PencilRecovery

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

/-! ## RHDirectionalSelection -/
section
variable {X : Type} {Q R S T A B : X → X → Prop}
variable {x y i j k z o e a b c d r s t : X}
variable {K L : X → X → X → Prop}

theorem directional_recover (s : rax_solution Q e K L) (ee : Q e e) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :=
  directional_from_views (views_recover s ee)

/-- One equation gives both graphs. The last conjunct records the
    same starting statement, including the rule for recording it. -/
theorem directional_select (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, value x y z ∧ S z e a
    let B (x y b : X) := ∃ z t o, value x y z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    ((∀ x y z, hs_dual C x y z ↔ B x y z) ∧ (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨mark,all⟩ := views_select (directional_derived given)
  refine ⟨mark,?_⟩
  intro e ee add mul value S C B
  obtain ⟨sol,unique,obs,dual,back,powers,_⟩ := all e ee
  exact ⟨sol,unique,obs,dual,back,powers,
    (hs_member_rule sol _).mp ⟨directional_recover sol ee,hs_member_rule sol⟩⟩

end

/-! ## RHOverlapSelection -/
section
variable {X : Type} {Q R S T A B : X → X → Prop}
variable {x y i j k z o e a b c d r s t : X}
variable {K L : X → X → X → Prop}

theorem overlap_recover (s : rax_solution Q e K L) (ee : Q e e) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :=
  overlap_reverse (directional_recover s ee)

/-- One equation gives both graphs. The last conjunct records the
    same starting statement, including the rule for recording it. -/
theorem overlap_select (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, value x y z ∧ S z e a
    let B (x y b : X) := ∃ z t o, value x y z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    ((∀ x y z, hs_dual C x y z ↔ B x y z) ∧ (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)) ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨mark,all⟩ := directional_select (overlap_forward given)
  refine ⟨mark,?_⟩
  intro e ee add mul value S C B
  obtain ⟨sol,unique,obs,dual,back,powers,_⟩ := all e ee
  exact ⟨sol,unique,obs,dual,back,powers,
    (hs_member_rule sol _).mp ⟨overlap_recover sol ee,hs_member_rule sol⟩⟩

end

/-! ## RHPencilProduct -/
section
variable {X : Type} {Q R S T A : X → X → Prop}
variable {x y u i k z o e a b d r s t : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

/-- On the unit axis, an admissible table naming the factor acts on
    any point by the very multiplication used in the cubic graphs. -/
theorem pencil_product (ee : Q e e) (r : SameViews Q R)
    (ea : ∀ t, R e t ↔ Q a t) :
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    ∀ x y, mul a x y ↔ ∀ t, R x t ↔ Q y t := by
  intro mul x y
  refine ⟨?_,fun name => .inr ⟨R,r,ea,name⟩⟩
  rintro (⟨zero,_⟩|⟨S,s,h,m⟩)
  · obtain ⟨t,_,rt⟩ := overlap_hit (bare_symmetric bare) ee r
    exact (zero t ((ea t).mp rt)).elim
  exact fun t => (pencil_pin bare ret ee r s (fun b => (ea b).trans (h b).symm) x t).trans (m t)

/-- A factor with one contact has an action on all points. It is
    invertible even on rows whose support has not been decided. -/
theorem pencil_inverse (ee : Q e e) (ea : Contact.A Q e a) (at' : Q a t) :
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    (∀ x, ∃ y, mul a x y ∧ ∀ z, mul a x z → Contact.Row Q y z) ∧
    ∃ b, Contact.A Q e b ∧ (∃ i, Q b i) ∧ mul a b e ∧ mul b a e ∧
      ∀ x y, mul a x y ↔ mul b y x := by
  intro mul
  obtain ⟨R,r,name,_⟩ := pencil_transport bare ret ee ea ⟨t,at'⟩
  have product := pencil_product bare ret ee r name
  constructor
  · intro x
    obtain ⟨y,xy⟩ := views_row (views_reverse r) x
    exact ⟨y,(product x y).mpr xy,fun z xz u => (xy u).symm.trans ((product x z).mp xz u)⟩
  have sym := bare_symmetric bare
  obtain ⟨S,s,rs,sr⟩ := views_inverse sym r
  obtain ⟨b,eb⟩ := views_row (views_reverse s) e
  have inv := pencil_product bare ret ee s eb
  have swap (x y : X) : mul a x y ↔ mul b y x :=
    ⟨fun xy => (inv y x).mpr (fun u =>
      (views_through s ((product x y).mp xy)).symm.trans (rs x u)),
     fun yx => (product x y).mpr (fun u =>
      (views_through r ((inv y x).mp yx)).symm.trans (sr y u))⟩
  obtain ⟨i,_,si⟩ := overlap_hit sym ee s
  exact ⟨b,((views_paired sym s).1.2.2 eb e).mp (.inl am_refl),⟨i,(eb i).mp si⟩,
    (swap b e).mpr ((inv e b).mpr eb),(swap e a).mp ((product e a).mpr name),swap⟩

end

/-! ## RHAffineMeasure -/
section
variable {X : Type} {Q R S T A : X → X → Prop}
variable {x y i k z o e a b d p r t h : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

/-- The unit law for a proposed factor is exactly its support test.
    The second equivalence then gives multiplication at every point. -/
theorem affine_factor (ee : Q e e) (ea : Contact.A Q e a) :
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    (mul a e a ↔ Origin Q a ∨ ∃ t, Q a t) ∧
    (mul a e a ↔ ∀ x, ∃ y, mul a x y) := by
  intro mul
  have classify {x y : X} (h : mul a x y) : Origin Q a ∨ ∃ t, Q a t := by
    rcases h with ⟨blank,_⟩|⟨R,r,name,_⟩
    · exact .inl blank
    obtain ⟨t,_,rt⟩ := overlap_hit (bare_symmetric bare) ee r
    exact .inr ⟨t,(name t).mp rt⟩
  have unit : Origin Q a ∨ (∃ t, Q a t) → mul a e a := by
    rintro (zero|present)
    · exact .inl ⟨zero,zero⟩
    obtain ⟨R,r,name,_⟩ := pencil_transport bare ret ee ea present
    exact .inr ⟨R,r,name,name⟩
  refine ⟨⟨classify,unit⟩,?_,?_⟩
  · intro h x
    rcases classify h with zero|⟨i,ai⟩
    · exact ⟨a,.inl ⟨zero,zero⟩⟩
    obtain ⟨y,xy,_⟩ := (pencil_inverse bare ret ee ea ai).1 x
    exact ⟨y,xy⟩
  intro all
  obtain ⟨_,prod⟩ := all e
  exact unit (classify prod)

/-- Evaluating the scalar pairing against the unit is precisely
    projection onto its direction by agreement of readings. -/
theorem affine_value (ee : Q e e) (x z : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    value x e z ↔ Contact.A Q e z ∧ Contact.Agree Q e x z := by
  intro value
  have sym := bare_symmetric bare
  constructor
  · rintro ⟨ez,same⟩
    have read {a b : X} (h : ∀ R, SameViews Q R → (R e a ↔ R e b))
        (t : X) (et : Contact.A Q e t) (at' : Q a t) : Q b t := by
      obtain ⟨R,r,name,_⟩ := pencil_transport bare ret ee et ⟨a,sym _ _ at'⟩
      exact sym _ _ ((name b).mp ((h R r).mp ((name a).mpr (sym _ _ at'))))
    exact ⟨ez,fun t et => ⟨read same t et,read (fun R r => (same R r).symm) t et⟩⟩
  rintro ⟨ez,equal⟩
  refine ⟨ez,?_⟩
  intro R r
  have p := views_paired sym r
  obtain ⟨t,name⟩ := p.1.1 e
  have et := (p.1.2.2 name e).mp (.inl am_refl)
  exact ⟨fun h => (name z).mpr (sym _ _ ((equal t et).mp (sym _ _ ((name x).mp h)))),
         fun h => (name x).mpr (sym _ _ ((equal t et).mpr (sym _ _ ((name z).mp h))))⟩

/-- Geometric and arithmetic content of the remaining test at a single
    unit. Either implication is proved before invoking a solution. -/
theorem affine_axis (ee : Q e e) :
    (let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
     (∀ a, Contact.A Q e a → mul a e a) ∧
     (∀ k, Q k k → ∃ z, Contact.A Q e z ∧ Contact.Agree Q e k z)) ↔
    (∀ k, Q k k → (∃ R, SameViews Q R ∧ R k e) ∨ ¬ ∃ R, SameViews Q R ∧ R k e) := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  constructor
  · rintro ⟨unit,proj⟩ k kk
    obtain ⟨z,ez,kz⟩ := proj k kk
    rcases (affine_factor bare ret ee ez).1.mp (unit z ez) with zero|⟨t,zt⟩
    · right
      intro h
      obtain ⟨a,ka,ea⟩ := (pencil_visible bare ret kk e).mpr h
      obtain ⟨b,eb,kb⟩ := pencil_reciprocal bare live kk ka ea
      exact zero b ((kz b eb).mp kb)
    obtain ⟨b,eb,zb⟩ := pencil_move_hit bare live ee ez zt (.inl am_refl) ee
    exact .inl ((pencil_visible bare ret kk e).mp
      (pencil_reciprocal bare live ee eb ((kz b eb).mpr zb)))
  intro tests
  have test : ∀ k, Q k k →
      (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a := by
    intro k kk
    rcases tests k kk with yes|no
    · exact .inr ((pencil_visible bare ret kk e).mpr yes)
    exact .inl (fun a ka ea => no ((pencil_visible bare ret kk e).mp ⟨a,ka,ea⟩))
  have read := pencil_all bare live ee test ee
  constructor
  · intro a ea
    apply (affine_factor bare ret ee ea).1.mpr
    rcases read a with quiet|⟨t,_,at'⟩
    · left
      intro t at'
      obtain ⟨b,eb,ab⟩ := pencil_move_hit bare live ee ea at' (.inl am_refl) ee
      exact quiet b eb ab
    exact .inr ⟨t,at'⟩
  intro k _
  rcases read k with quiet|⟨t,et,kt⟩
  · obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
    exact ⟨o,.inr (fun ⟨i,_,oi⟩ => zero i oi),
      fun t et => ⟨fun kt => (quiet t et kt).elim,fun ot => (zero t ot).elim⟩⟩
  obtain ⟨z,ez,zt,_⟩ := overlap_represent sym live ee et kt
  exact ⟨z,ez,pencil_agree_hit bare live ee et kt zt⟩

end

/-! ## RHPencilSelection -/
section
variable {X : Type} {Q R S T A B : X → X → Prop}
variable {x y i j k z o e a b c d r s t : X}
variable {K L : X → X → X → Prop}

theorem pencil_recover (s : rax_solution Q e K L) (ee : Q e e) :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a :=
  pencil_reverse (overlap_recover s ee)

/-- One equation gives both graphs. The last conjunct records the
    same starting statement, including the rule for recording it. -/
theorem pencil_select (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, value x y z ∧ S z e a
    let B (x y b : X) := ∃ z t o, value x y z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    ((∀ x y z, hs_dual C x y z ↔ B x y z) ∧ (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨mark,all⟩ := overlap_select (pencil_forward given)
  refine ⟨mark,?_⟩
  intro e ee add mul value S C B
  obtain ⟨sol,unique,obs,dual,back,powers,_⟩ := all e ee
  exact ⟨sol,unique,obs,dual,back,powers,
    (hs_member_rule sol _).mp ⟨pencil_recover sol ee,hs_member_rule sol⟩⟩

end

/-! ## RHStableReturn -/
section
variable {X : Type} {Q R S T A : X → X → Prop}
variable {x y i j k z o e a b d t : X}

/-- Extract the entry equations and settle the comparison at EVERY
    unit. The decision is a conclusion of the full test. -/
theorem stable_full_read (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) ∧
    ∀ e, Q e e → ∀ k, Q k k →
      (∃ R, SameViews Q R ∧ R k e) ∨ ¬ ∃ R, SameViews Q R ∧ R k e := by
  obtain ⟨hit,bare,all⟩ := overlap_forward (pencil_forward given)
  obtain ⟨ret,dec⟩ := (overlap_boundary bare).mp all
  refine ⟨⟨hit,bare,ret⟩,?_⟩
  intro e ee k kk
  have same := pencil_visible bare ret kk e
  exact (dec k e kk (.inr ee)).imp same.mp (fun no h => no (same.mpr h))

/-- Precisely what is set aside in the weaker question. Neither
    implication needs the existence of a solution or any motion. -/
theorem stable_full_iff :
    ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) ↔
    ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) ∧
    ∃ e, Q e e ∧ ∀ k, Q k k →
      (∃ R, SameViews Q R ∧ R k e) ∨ ¬ ∃ R, SameViews Q R ∧ R k e := by
  constructor
  · intro h
    obtain ⟨entries,all⟩ := stable_full_read h
    obtain ⟨e,_,ee,_⟩ := bare_unit entries.2.1 entries.1
    exact ⟨entries,e,ee,all e ee⟩
  rintro ⟨⟨hit,bare,ret⟩,test⟩
  have dec := ((pencil_boundary bare ret).mpr test).2
  exact pencil_reverse ⟨hit,bare,overlap_upgrade bare ret dec⟩

end

/-! ## RHStableRows -/
section
variable {X : Type} {Q S T A : X → X → Prop}
variable {x y u v i j k z o e f a b c d t : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
include bare

/-- A positive column supplies a difference ending at a blank. The
    difference is blank by double negation, hence the rows coincide. -/
theorem stable_row (h : ¬ ¬ Contact.Row Q x y) : Contact.Row Q x y := by
  have go {a b : X} (nn : ¬ ¬ Contact.Row Q a b) (t : X) (bt : Q b t) : Q a t := by
    obtain ⟨o,d,_,zero,link,_⟩ := (bare a b t).mp bt
    have vanishes := projection_zero bare zero link
    have blank : Origin Q d := fun i di => nn (fun ab => vanishes.mpr ab i di)
    exact (vanishes.mp blank t).mpr bt
  exact fun t => ⟨go (fun no => h (fun xy => no (fun i => (xy i).symm))) t, go h t⟩

variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include live

/-- A transverse pair separates all rows. Even double negations
    of the two readings suffice. -/
theorem stable_separation (ee : Q e e) (fi : Q f i)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a) (jj : Q j j)
    (active : ¬ (∀ a, Contact.A Q e a → ¬ Q j a)) :
    Contact.Row Q x y ↔ (¬ ¬ Contact.Agree Q f x y) ∧ (¬ ¬ Contact.Agree Q j x y) := by
  refine ⟨fun h => ⟨fun no => no (fun t _ => h t),fun no => no (fun t _ => h t)⟩,?_⟩
  rintro ⟨nf,nj⟩
  exact stable_row bare (fun no => nf (fun hf => nj (fun hj =>
    pencil_not_distinct bare live ee fi off jj active hf hj no)))

/-- Testing against a refutation permits any direction, including
    one for which neither a contact nor blankness has been given. -/
theorem stable_transport (k : X) (link : ActiveLink Q x y u v) :
    (¬ ¬ Contact.Agree Q k x y) ↔ (¬ ¬ Contact.Agree Q k u v) := by
  have go {a b c d : X} (edge : ActiveLink Q a b c d)
      (pos : ¬ ¬ Contact.Agree Q k a b) (no : ¬ Contact.Agree Q k c d) : False := by
    apply pos
    intro ab
    have blank : Origin Q k := by
      intro t kt
      obtain ⟨j,jj,dir⟩ := pencil_cover bare live kt
      exact pencil_weak bare live jj edge (fun z jz => ab z ((dir z).mp jz))
        (fun cd => no (fun z kz => cd z ((dir z).mpr kz)))
    have row : Contact.Row Q a b := fun t => ab t (.inr (fun ⟨z,kz,_⟩ => blank z kz))
    exact no (fun t _ => (projection_diagonal bare edge).mp row t)
  exact ⟨go link,go (active_rev link)⟩

/-- A reading of a difference against a blank is entirely negative. -/
theorem stable_difference (k : X) (zero : Origin Q o) (link : ActiveLink Q x y d o) :
    (¬ ¬ Contact.Agree Q k x y) ↔ ∀ t, Contact.A Q k t → ¬ Q d t := by
  apply (stable_transport bare live k link).trans
  exact ⟨fun nn t kt dt => nn (fun h => zero t ((h t kt).mp dt)),
    fun quiet no => no (fun t kt => ⟨fun dt => (quiet t kt dt).elim,fun ot => (zero t ot).elim⟩)⟩

end

/-! ## RHStableSides -/
section
variable {X : Type} {Q S T A : X → X → Prop}
variable {x y u v i k z o e f a b c d p t : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- For testing a negative conclusion, one may project any given row
    onto an axis in a direction active there. -/
theorem stable_project (kk : Q k k) (zero : Origin Q o)
    (active : ¬ (∀ t, Contact.A Q e t → ¬ Q k t)) (x : X) :
    ¬ ¬ ∃ a, Contact.A Q e a ∧ Contact.Agree Q k x a := by
  intro no
  have sym := bare_symmetric bare
  have quiet : ∀ t, Contact.A Q k t → ¬ Q x t := by
    intro t kt xt
    apply active
    intro b eb kb
    obtain ⟨a,ea,ta⟩ := pencil_move_hit bare live kk kt (sym _ _ xt) eb kb
    exact no ⟨a,ea,pencil_agree_hit bare live kk kt xt (sym _ _ ta)⟩
  exact no ⟨o,.inr (fun ⟨i,_,oi⟩ => zero i oi),fun i ki =>
    ⟨fun xi => (quiet i ki xi).elim,fun oi => (zero i oi).elim⟩⟩

/-- Equal increments have equal transverse readings on opposite
    sides. Project the four corners along k with the same first image.
    Cancellation on the projecting axis identifies the other images. -/
theorem stable_rectangle (ee : Q e e) (ff : Q f f)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a)
    (kk : Q k k) (link : ActiveLink Q x y u v)
    (xy : Contact.Agree Q f x y) (xu : Contact.Agree Q k x u) :
    ¬ ¬ Contact.Agree Q k y v := by
  intro no
  apply pencil_weak bare live ff link xy
  intro uv
  have active : ¬ (∀ t, Contact.A Q e t → ¬ Q k t) := by
    intro silent
    have apart : ¬ Contact.A Q k f := by
      intro kf
      obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) kk kf ff
      apply no
      intro a ka
      have fa := local_incidence ((p.1.2.2 m a).mp (local_incidence ka))
      exact (xy a fa).symm.trans ((xu a ka).trans (uv a fa))
    exact apart (.inr (fun ⟨_,kt,ft⟩ =>
      apart (.inl (bare_silent_meet bare ee off silent ft kt))))
  obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
  have project := stable_project bare live kk zero active
  apply project x
  rintro ⟨a,ea,xa⟩
  apply project y
  rintro ⟨b,eb,yb⟩
  apply project v
  rintro ⟨c,ec,vc⟩
  have left : ActiveLink Q x y a b :=
    fun _ good => good e ee f f ff off k x y a b active xy ea eb xa yb
  have right : ActiveLink Q u v a c :=
    fun _ good => good e ee f f ff off k u v a c active uv ea ec
      (fun t kt => (xu t kt).symm.trans (xa t kt)) vc
  have bc := bare_projection_cancel bare (active_join (active_rev left) (active_join link right))
  exact no (fun t kt => (yb t kt).trans ((bc t).trans (vc t kt).symm))

/-- The direction transverse to the displacement can be recovered
    whichever of its two endpoints has a positive column. -/
theorem stable_unit_side (kk : Q k k) (link : ActiveLink Q x y u v)
    (xu : Contact.Agree Q k x u) : ¬ ¬ Contact.Agree Q k y v := by
  intro no
  have impossible {f : X} (ff : Q f f) (xy : Contact.Agree Q f x y) : False := by
    obtain ⟨_,ee,_,off⟩ := overlap_perpendicular bare live ff
    exact stable_rectangle bare live ee ff off kk link xy xu no
  have blankY : Origin Q y := by
    intro t yt
    obtain ⟨_,ff,xy⟩ := pencil_common bare live x y t yt
    exact impossible ff xy
  have bx : Origin Q x := by
    intro t xt
    obtain ⟨_,ff,yx⟩ := pencil_common bare live y x t xt
    exact impossible ff (fun i fi => (yx i fi).symm)
  exact impossible kk (fun t _ => ⟨fun xt => (bx t xt).elim,fun yt => (blankY t yt).elim⟩)

omit live in
/-- Cancellation permits different names of the common point. -/
theorem stable_cancel (link : ActiveLink Q x y u v) (row : Contact.Row Q x u) :
    Contact.Row Q y v := by
  have go {a b c d : X} (l : ActiveLink Q a b c d) (ac : Contact.Row Q a c)
      (t : X) (bt : Q b t) : Q d t := by
    obtain ⟨_,_,_,zero,left,_⟩ := (bare a b t).mp bt
    have rename := projection_rename left (fun h => zero t ((h t).mp bt)) ac am_refl
    exact (bare_projection_cancel bare (active_join (active_rev rename) l) t).mp bt
  exact fun t => ⟨go link row t,go (active_rev link) (fun i => (row i).symm) t⟩

/-- Along every direction, moving by one common displacement
    preserves and reflects double-negated agreement. -/
theorem stable_sides (k : X) (link : ActiveLink Q x y u v) :
    (¬ ¬ Contact.Agree Q k x u) ↔ (¬ ¬ Contact.Agree Q k y v) := by
  have go {a b c d : X} (l : ActiveLink Q a b c d)
      (h : ¬ ¬ Contact.Agree Q k a c) (no : ¬ Contact.Agree Q k b d) : False := by
    apply h
    intro ac
    have blank : Origin Q k := by
      intro t kt
      obtain ⟨_,jj,dir⟩ := pencil_cover bare live kt
      exact stable_unit_side bare live jj l (fun z jz => ac z ((dir z).mp jz))
        (fun bd => no (fun z kz => bd z ((dir z).mpr kz)))
    have row : Contact.Row Q a c := fun t => ac t (.inr (fun ⟨i,ki,_⟩ => blank i ki))
    exact no (fun t _ => stable_cancel bare l row t)
  exact ⟨go link,go (projection_flip link)⟩

end

/-! ## RHAffineCut -/
section
variable {X : Type} {Q S T A : X → X → Prop}
variable {x y u v j k z o e a b c d p q r s t g h m n : X}

theorem affine_sym (h : Contact.Agree Q k x y) : Contact.Agree Q k y x :=
  fun t kt => (h t kt).symm

theorem affine_chain (h : Contact.Agree Q k x y) (g : Contact.Agree Q k y z) :
    Contact.Agree Q k x z :=
  fun t kt => (h t kt).trans (g t kt)

theorem affine_flip (diff : ¬ Contact.A Q k j) : ¬ Contact.A Q j k :=
  fun jk => diff (local_incidence jk)

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- A single pair of points distinguishes two directions. -/
theorem affine_gap (kk : Q k k) (jj : Q j j)
    (xy : Contact.Agree Q k x y) (miss : ¬ Contact.Agree Q j x y) :
    ¬ Contact.A Q k j := by
  intro kj
  obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) kk kj jj
  exact miss (fun t jt => xy t (local_incidence ((p.1.2.2 m t).mpr (local_incidence jt))))

omit live in
theorem affine_active (ee : Q e e) (off : ∀ t, Contact.A Q e t → ¬ Q k t)
    (diff : ¬ Contact.A Q k j) : ¬ (∀ t, Contact.A Q e t → ¬ Q j t) := by
  intro silent
  exact diff (.inr (fun ⟨_,kt,jt⟩ =>
    diff (.inl (bare_silent_meet bare ee silent off jt kt))))

theorem affine_separate (kk : Q k k) (jj : Q j j) (diff : ¬ Contact.A Q k j)
    (kx : Contact.Agree Q k x y) (jx : Contact.Agree Q j x y) :
    Contact.Row Q x y := by
  obtain ⟨_,ee,_,off⟩ := overlap_perpendicular bare live kk
  exact (stable_separation bare live ee kk off jj (affine_active bare ee off diff)).mpr
    ⟨fun no => no kx,fun no => no jx⟩

/-- Intersect two prescribed readings under double negation.
    Project when one is silent and look for a common contact otherwise. -/
theorem affine_cut (kk : Q k k) (jj : Q j j) (diff : ¬ Contact.A Q k j) (x y : X) :
    ¬ ¬ ∃ z, Contact.Agree Q k x z ∧ Contact.Agree Q j y z := by
  intro no
  have sym := bare_symmetric bare
  obtain ⟨o,_,_,zero,_⟩ := (bare k k k).mp kk
  have get {u v a b : X} (aa : Q a a) (bb : Q b b) (gap : ¬ Contact.A Q a b)
      (absent : ¬ ∃ z, Contact.Agree Q a u z ∧ Contact.Agree Q b v z) :
      ¬ (∀ t, Contact.A Q a t → ¬ Q u t) := by
    intro quiet
    obtain ⟨_,ee,back,off⟩ := overlap_perpendicular bare live aa
    apply stable_project bare live bb zero (affine_active bare ee off gap) v
    rintro ⟨z,ez,vz⟩
    exact absent ⟨z,fun t at' => ⟨fun ut => (quiet t at' ut).elim,
      fun zt => (pencil_quiet bare live ee back ez t at' zt).elim⟩,vz⟩
  apply get kk jj diff no
  intro t kt xt
  apply get (u:=y) (v:=x) jj kk (affine_flip diff) (fun ⟨z,s,r⟩ => no ⟨z,r,s⟩)
  intro u ju yu
  have tu : Contact.A Q t u := by
    right
    rintro ⟨z,tz,uz⟩
    exact no ⟨z,pencil_agree_hit bare live kk kt xt (sym _ _ tz),
      pencil_agree_hit bare live jj ju yu (sym _ _ uz)⟩
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym kk kt (sym _ _ xt)
  obtain ⟨_,_,q,n⟩ := overlap_reach live sym jj ju (sym _ _ yu)
  have ku := local_incidence ((p.1.2.2 m u).mpr (local_incidence tu))
  exact diff ((q.1.2.2 n k).mpr ku)

/-- Two parallel sides project to a common ordered pair. -/
theorem affine_box (kk : Q k k) (jj : Q j j) (diff : ¬ Contact.A Q k j)
    (ab : Contact.Agree Q k a b) (cd : Contact.Agree Q k c d)
    (ac : Contact.Agree Q j a c) (bd : Contact.Agree Q j b d) :
    ¬ ¬ ActiveLink Q a b c d := by
  intro no
  obtain ⟨e,ee,_,off⟩ := overlap_perpendicular bare live kk
  obtain ⟨o,_,_,zero,_⟩ := (bare k k k).mp kk
  have act := affine_active bare ee off diff
  apply stable_project bare live jj zero act a
  rintro ⟨p,ep,ap⟩
  apply stable_project bare live jj zero act b
  rintro ⟨q,eq,bq⟩
  have first : ActiveLink Q a b p q :=
    fun _ good => good e ee k k kk off j a b p q act ab ep eq ap bq
  have second : ActiveLink Q c d p q :=
    fun _ good => good e ee k k kk off j c d p q act cd ep eq
      (affine_chain (affine_sym ac) ap) (affine_chain (affine_sym bd) bq)
  exact no (active_join first (active_rev second))

/-- Exchange the middle points of a noncollinear rectangle. -/
theorem affine_swap (kk : Q k k) (jj : Q j j) (diff : ¬ Contact.A Q k j)
    (ab : Contact.Agree Q k a b) (ac : Contact.Agree Q j a c)
    (edge : ActiveLink Q a b c d) : ¬ ¬ ActiveLink Q a c b d := by
  intro no
  apply pencil_weak bare live kk edge ab
  intro cd
  apply (stable_sides bare live j edge).mp (fun h => h ac)
  intro bd
  exact affine_box bare live jj kk (affine_flip diff) ac bd ab cd no

end

/-! ## RHAffineLines -/
section
variable {X : Type} {Q S T A : X → X → Prop}
variable {x y i j k z o e a b c d t : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- Every pair has a direction of agreement under double negation.
    With a contact at either end this direction exists outright. -/
theorem affine_line (hit : ∃ a b, Q a b) (x y : X) :
    ¬ ¬ ∃ k, Q k k ∧ Contact.Agree Q k x y := by
  intro no
  have left : Origin Q x := by
    intro t xt
    obtain ⟨k,kk,yx⟩ := pencil_common bare live y x t xt
    exact no ⟨k,kk,affine_sym yx⟩
  have right : Origin Q y := by
    intro t yt
    exact no (pencil_common bare live x y t yt)
  obtain ⟨e,_,ee,_⟩ := bare_unit bare hit
  exact no ⟨e,ee,fun t _ => ⟨fun xt => (left t xt).elim,fun yt => (right t yt).elim⟩⟩

theorem affine_other (kk : Q k k) : ∃ j, Q j j ∧ ¬ Contact.A Q k j := by
  obtain ⟨j,jj,off,_⟩ := overlap_perpendicular bare live kk
  exact ⟨j,jj,fun kj => off j kj jj⟩

/-- Separate the names of two rows from the displacement they name. -/
theorem affine_rename (hit : ∃ a b, Q a b) (ac : Contact.Row Q a c) (bd : Contact.Row Q b d) :
    ¬ ¬ ActiveLink Q a b c d := by
  intro no
  apply affine_line bare live hit a b
  rintro ⟨k,kk,ab⟩
  obtain ⟨_,jj,gap⟩ := affine_other bare live kk
  exact affine_box bare live kk jj gap ab
    (fun i ki => (ac i).symm.trans ((ab i ki).trans (bd i)))
    (fun i _ => ac i) (fun i _ => bd i) no

theorem affine_diagonals (hit : ∃ a b, Q a b) (ab : Contact.Row Q a b) (cd : Contact.Row Q c d) :
    ¬ ¬ ActiveLink Q a b c d := by
  intro no
  apply affine_line bare live hit a c
  rintro ⟨k,kk,ac⟩
  obtain ⟨_,jj,gap⟩ := affine_other bare live kk
  exact affine_box bare live jj kk (affine_flip gap)
    (fun i _ => ab i) (fun i _ => cd i) ac
    (fun i ki => (ab i).symm.trans ((ac i ki).trans (cd i))) no

omit live in
/-- Either the unit or a blank is outside the prescribed line. -/
theorem affine_outside (kk : Q k k) (x : X) :
    ¬ ¬ ∃ z, ¬ Contact.Agree Q k x z := by
  intro no
  obtain ⟨o,_,_,zero,_⟩ := (bare k k k).mp kk
  exact no ⟨k,fun xk => no ⟨o,fun xo =>
    zero k ((xo k (.inl am_refl)).mp ((xk k (.inl am_refl)).mpr kk))⟩⟩

/-- Joining a point outside a line to two distinct points on it
    produces two distinct directions. -/
theorem affine_fan (kk : Q k k) (ii : Q i i) (jj : Q j j)
    (xy : Contact.Agree Q k x y) (out : ¬ Contact.Agree Q k x z)
    (xz : Contact.Agree Q i x z) (yz : Contact.Agree Q j y z) (ne : ¬ Contact.Row Q x y) :
    ¬ Contact.A Q i j := by
  apply affine_gap bare live ii jj xz
  intro same
  have jk := affine_gap bare live jj kk same out
  exact ne (affine_separate bare live jj kk jk (affine_chain same (affine_sym yz)) xy)

end

/-! ## RHAffineLift -/
section
variable {X : Type} {Q S T A : X → X → Prop}
variable {x u v k z o e a b c d p q s t h : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- A construction off the given line. The two equal displacements
    AB and CD have a common copy XZ. Factoring via E lets us compare
    the remaining sides using only transverse rectangles. -/
theorem affine_lift (kk : Q k k) (ss : Q s s) (tt : Q t t) (uu : Q u u) (vv : Q v v)
    (ks : ¬ Contact.A Q k s) (kt : ¬ Contact.A Q k t) (ku : ¬ Contact.A Q k u)
    (kv : ¬ Contact.A Q k v) (su : ¬ Contact.A Q s u) (sv : ¬ Contact.A Q s v)
    (tu : ¬ Contact.A Q t u) (tv : ¬ Contact.A Q t v) (uv : ¬ Contact.A Q u v)
    (ab : Contact.Agree Q k a b) (ac : Contact.Agree Q k a c)
    (ae : Contact.Agree Q s a e) (eb : Contact.Agree Q t e b)
    (link : ActiveLink Q a b c d) : ¬ ¬ ActiveLink Q a c b d := by
  intro no
  apply affine_cut bare live uu vv uv a c
  rintro ⟨x,ax,cx⟩
  apply affine_cut bare live kk uu ku x b
  rintro ⟨z,xz,bz⟩
  apply affine_box bare live kk uu ku ab xz ax bz
  intro abxz
  apply affine_box bare live uu kk (affine_flip ku) ax bz ab xz
  intro axbz
  apply pencil_weak bare live kk link ab
  intro cd
  apply affine_swap bare live kk vv kv cd cx (active_join (active_rev link) abxz)
  intro cxdz
  apply affine_cut bare live ss uu su x e
  rintro ⟨p,xp,ep⟩
  apply affine_box bare live ss uu su ae xp ax ep
  intro aexp
  apply affine_box bare live uu ss (affine_flip su) ax ep ae xp
  intro axep
  apply affine_cut bare live ss kk (affine_flip ks) c e
  rintro ⟨q,cq,eq⟩
  apply affine_box bare live ss kk (affine_flip ks) ae cq ac eq
  intro aecq
  apply affine_box bare live kk ss ks ac eq ae cq
  intro aceq
  apply affine_swap bare live ss vv sv cq cx (active_join (active_rev aecq) aexp)
  intro cxqp
  apply affine_swap bare live uu tt (affine_flip tu) ep eb (active_join (active_rev axep) axbz)
  intro ebpz
  apply pencil_weak bare live tt ebpz eb
  intro pz
  apply pencil_weak bare live vv cxqp cx
  intro qp
  have qpdz := active_join (active_rev cxqp) cxdz
  apply affine_swap bare live vv tt (affine_flip tv) (affine_sym qp) pz (projection_flip qpdz)
  intro pzqd
  apply affine_swap bare live tt kk (affine_flip kt) eb eq (active_join ebpz pzqd)
  intro eqbd
  exact no (active_join aceq eqbd)

/-- The four lines from E supply all directions required in the
    construction. Distinctness comes from the original four rows. -/
theorem affine_collinear (kk : Q k k) (ab : Contact.Agree Q k a b)
    (ac : Contact.Agree Q k a c) (ad : Contact.Agree Q k a d)
    (nac : ¬ Contact.Row Q a c)
    (nad : ¬ Contact.Row Q a d) (nbc : ¬ Contact.Row Q b c)
    (nbd : ¬ Contact.Row Q b d) (ncd : ¬ Contact.Row Q c d)
    (link : ActiveLink Q a b c d) : ¬ ¬ ActiveLink Q a c b d := by
  intro no
  have line := affine_line bare live ⟨k,k,kk⟩
  apply affine_outside bare kk a
  rintro ⟨e,out⟩
  apply line a e
  rintro ⟨s,ss,ae⟩
  apply line b e
  rintro ⟨t,tt,be⟩
  apply line c e
  rintro ⟨u,uu,ce⟩
  apply line d e
  rintro ⟨v,vv,de⟩
  have outB : ¬ Contact.Agree Q k b e := fun h => out (affine_chain ab h)
  have outC : ¬ Contact.Agree Q k c e := fun h => out (affine_chain ac h)
  have outD : ¬ Contact.Agree Q k d e := fun h => out (affine_chain ad h)
  exact affine_lift bare live kk ss tt uu vv
    (affine_flip (affine_gap bare live ss kk ae out))
    (affine_flip (affine_gap bare live tt kk be outB))
    (affine_flip (affine_gap bare live uu kk ce outC))
    (affine_flip (affine_gap bare live vv kk de outD))
    (affine_fan bare live kk ss uu ac out ae ce nac)
    (affine_fan bare live kk ss vv ad out ae de nad)
    (affine_fan bare live kk tt uu (affine_chain (affine_sym ab) ac) outB be ce nbc)
    (affine_fan bare live kk tt vv (affine_chain (affine_sym ab) ad) outB be de nbd)
    (affine_fan bare live kk uu vv (affine_chain (affine_sym ac) ad) outC ce de ncd)
    ab ac ae (affine_sym be) link no

end

/-! ## RHAffineExchange -/
section
variable {X : Type} {Q S T A : X → X → Prop}
variable {x j k z o e a b c d t h l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- Under reference-free return of entries, every parallelogram
    permits exchange of its two sides under double negation. -/
theorem affine_exchange (hit : ∃ a b, Q a b) (edge : ActiveLink Q a b c d) :
    ¬ ¬ ActiveLink Q a c b d := by
  intro no
  have nac : ¬ Contact.Row Q a c := fun h =>
    affine_diagonals bare live hit h (stable_cancel bare edge h) no
  have nbd : ¬ Contact.Row Q b d := fun h =>
    nac (stable_cancel bare (projection_flip edge) h)
  have ncd : ¬ Contact.Row Q c d := fun h =>
    affine_rename bare live hit ((projection_diagonal bare edge).mpr h) h no
  have nbc : ¬ Contact.Row Q b c := by
    intro bc
    apply affine_rename bare live hit (a:=a) am_refl (am_rev bc)
    intro acab
    apply affine_rename bare live hit (b:=d) (am_rev bc) am_refl
    intro cdbd
    exact no (active_join acab (active_join edge cdbd))
  have nad : ¬ Contact.Row Q a d := by
    intro ad
    apply affine_rename bare live hit (b:=c) ad am_refl
    intro acdc
    apply affine_rename bare live hit (a:=b) am_refl ad
    intro babd
    exact no (active_join acdc (active_join (active_rev (projection_flip edge)) babd))
  apply affine_line bare live hit a b
  rintro ⟨k,kk,ab⟩
  apply pencil_weak bare live kk edge ab
  intro cd
  apply affine_line bare live hit a c
  rintro ⟨j,jj,ac⟩
  have other : ¬ Contact.Agree Q k a c :=
    fun same => affine_collinear bare live kk ab same (affine_chain same cd)
      nac nad nbc nbd ncd edge no
  exact affine_swap bare live kk jj (affine_flip (affine_gap bare live jj kk ac other)) ab ac edge no

omit live in
/-- Finish a link into a blank by constructing the difference
    and identifying its entire output row. -/
theorem affine_end (zero : Origin Q o) (bt : Q b t) (nn : ¬ ¬ ActiveLink Q a b c o) :
    ActiveLink Q a b c o := by
  obtain ⟨d,l⟩ := projection_difference bare zero bt a
  have dc : Contact.Row Q d c := stable_row bare (fun no => nn (fun h =>
    no (projection_unique bare l h)))
  exact active_join l (projection_rename (active_rev l)
    (fun h => zero t ((h t).mpr bt)) dc am_refl)

end

/-! ## RHAffineCover -/
section
variable {X : Type} {Q S T A : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

omit live in
/-- A difference ending at a blank lies on a unit direction.
    At either end of a generating edge, projecting a pair whose
    first point is blank puts the second on the projecting axis. -/
theorem affine_cover_difference (zero : Origin Q o) (yt : Q y t)
    (l : ActiveLink Q x y d o) : ∃ e, Q e e ∧ Contact.A Q e d := by
  let F := fun a b => Origin Q a → ∃ e, Q e e ∧ Contact.A Q e b
  have same : F y x ↔ F o d := by
    apply projection_flip l
    intro e ee f i fi off k r s p q act rs _ eq _ sq
    refine ⟨fun _ _ => ⟨e,ee,eq⟩,fun _ zr => ?_⟩
    have er : Contact.A Q e r := .inr (fun ⟨u,_,ru⟩ => zr u ru)
    have row := bare_project bare ee fi off act rs er eq sq
    exact ⟨e,ee,views_replace eq (am_rev row)⟩
  exact same.mp (fun zy => (zy t yt).elim) zero

/-- One live opposite is enough to cover the whole space.
    Write x as the difference of x minus k and the opposite of k. -/
theorem affine_cover_all (zero : Origin Q o) (kt : Q k t) (ni : Q n i)
    (opp : ActiveLink Q o k n o) (x : X) :
    ∃ e, Q e e ∧ Contact.A Q e x := by
  obtain ⟨d,l⟩ := projection_difference bare zero kt x
  have hit : ∃ a b, Q a b := ⟨k,t,kt⟩
  apply affine_cover_difference bare zero ni (x:=d)
  apply affine_end bare zero ni
  intro no
  apply affine_exchange bare live hit l
  intro xd
  exact affine_exchange bare live hit (active_join (projection_flip xd) opp) no

/-- Under the two entry equations, deciding support on the unit
    directions and deciding it on the whole space are equivalent.
    No comparison between two different directions is used as input. -/
theorem affine_status (hit : ∃ i j, Q i j) :
    (∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨ ∃ t, Q x t) ↔
    (∀ x, Origin Q x ∨ ∃ t, Q x t) := by
  refine ⟨?_,fun all _ x _ _ => all x⟩
  intro axes x
  obtain ⟨k,t,kt⟩ := hit
  obtain ⟨o,_,_,zero,_⟩ := (bare k k t).mp kt
  obtain ⟨n,opp,nz,_⟩ := projection_opposite bare zero kt
  obtain ⟨e,ee,en⟩ := affine_cover_difference bare zero kt opp
  obtain ⟨i,ni⟩ := (axes e n ee en).resolve_left nz
  obtain ⟨j,jj,jx⟩ := affine_cover_all bare live zero kt ni opp x
  exact axes j x jj jx

/-- At a blank subtrahend subtraction is the original row.
    Here arbitrary names of the two blanks are allowed. -/
theorem affine_blank (ee : Q e e) (ex : Contact.A Q e x) (xy : Contact.Row Q x y)
    (zero : Origin Q o) (blank : Origin Q w) : ActiveLink Q x o y w := by
  obtain ⟨f,ff,off,back⟩ := overlap_perpendicular bare live ee
  exact fun _ good => good e ee f f ff off e x o y w (fun no => no e (.inl am_refl) ee)
    (fun t ft => ⟨fun xt => (pencil_quiet bare live ee back ex t ft xt).elim,
      fun ot => (zero t ot).elim⟩)
    (views_replace ex xy) (.inr (fun ⟨i,_,wi⟩ => blank i wi))
    (fun t _ => xy t)
    (fun t _ => ⟨fun ot => (zero t ot).elim,fun wt => (blank t wt).elim⟩)

variable (hit : ∃ i j, Q i j) (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include hit total

theorem affine_cover (x : X) : ∃ e, Q e e ∧ Contact.A Q e x := by
  rcases total x with zero|⟨t,xt⟩
  · obtain ⟨e,_,ee,_⟩ := bare_unit bare hit
    exact ⟨e,ee,.inr (fun ⟨i,_,xi⟩ => zero i xi)⟩
  obtain ⟨e,ee,dir⟩ := pencil_cover bare live xt
  exact ⟨e,ee,(dir x).mpr (.inl am_refl)⟩

theorem affine_difference (zero : Origin Q o) (x y : X) :
    ∃ d, ActiveLink Q x y d o := by
  rcases total y with blank|⟨t,yt⟩
  · obtain ⟨_,ee,ex⟩ := affine_cover bare live hit total x
    exact ⟨x,affine_blank bare live ee ex am_refl blank zero⟩
  exact projection_difference bare zero yt x

/-- With support settled, double negation may be removed from
    links on arbitrary pairs, including four blank endpoints. -/
theorem affine_exact (nn : ¬ ¬ ActiveLink Q a b c d) : ActiveLink Q a b c d := by
  obtain ⟨i,j,ij⟩ := hit
  have someHit : ∃ a b, Q a b := ⟨i,j,ij⟩
  obtain ⟨o,_,_,zero,_⟩ := (bare i i j).mp ij
  have go {r s u v h : X} (sh : Q s h) (weak : ¬ ¬ ActiveLink Q r s u v) :
      ActiveLink Q r s u v := by
    obtain ⟨_,l⟩ := projection_difference bare zero sh r
    obtain ⟨_,g⟩ := affine_difference bare live someHit total zero u v
    have cmp := projection_compare bare zero zero sh l g
    exact cmp.mpr (stable_row bare (fun no => weak (fun t => no (cmp.mp t))))
  rcases total b with zb|⟨_,bt⟩
  · rcases total d with zd|⟨_,dt⟩
    · obtain ⟨_,ee,ea⟩ := affine_cover bare live someHit total a
      have bd : Contact.Row Q b d :=
        fun i => ⟨fun bi => (zb i bi).elim,fun di => (zd i di).elim⟩
      have ac := stable_row bare (x:=a) (y:=c) (fun no =>
        nn (fun l => no (stable_cancel bare (projection_flip l) bd)))
      exact affine_blank bare live ee ea ac zb zd
    exact active_rev (go dt (fun no => nn (fun l => no (active_rev l))))
  exact go bt nn

theorem affine_interchange (l : ActiveLink Q a b c d) : ActiveLink Q a c b d :=
  affine_exact bare live hit total (affine_exchange bare live hit l)

end

/-! ## RHAffineReturn -/
section
variable {X : Type} {Q R S T A : X → X → Prop}
variable {x y k z o e a b d t : X}

/-- Acting at the unit, restricted to the unit axes, suffices
    to classify every row in the ambient geometry. -/
theorem affine_all_units (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∀ e, Q e e →
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    ∀ a, Contact.A Q e a → mul a e a) ↔
    (∀ x, Origin Q x ∨ ∃ t, Q x t) := by
  obtain ⟨hit,bare,ret⟩ := entries
  have live := overlap_uniform_of_entry (bare_symmetric bare) ret
  apply Iff.trans _ (affine_status bare live hit)
  exact ⟨fun unit e a ee ea => (affine_factor bare ret ee ea).1.mp (unit e ee a ea),
    fun dec e ee a ea => (affine_factor bare ret ee ea).1.mpr (dec e a ee ea)⟩

end

/-! ## RHAffineSum -/
section
variable {X : Type} {Q S T A : X → X → Prop}
variable {x y k z o e a b d r t w l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- Replacing the chosen blank in the addition graph. -/
theorem affine_origin (hit : ∃ a b, Q a b) (zero : Origin Q o)
    (step : ∃ w, Origin Q w ∧ ActiveLink Q w a x y) : ¬ ¬ ActiveLink Q o a x y := by
  obtain ⟨w,blank,l⟩ := step
  have ow : Contact.Row Q o w :=
    fun t => ⟨fun ot => (zero t ot).elim,fun wt => (blank t wt).elim⟩
  exact fun no => affine_rename bare live hit (b:=a) ow am_refl (fun r => no (active_join r l))

end

/-! ## RHAffineGroup -/
section
variable {X : Type} {Q S T A : X → X → Prop}
variable {x y u v i j k z o e a d r t h n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live
variable (hit : ∃ i j, Q i j) (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include hit total

/-- Construct x+y by subtracting the opposite of x from y. -/
theorem affine_total (zero : Origin Q o) (a x : X) :
    ∃ y, ActiveLink Q o a x y := by
  obtain ⟨n,opp⟩ := affine_difference bare live hit total zero o a
  obtain ⟨y,sub⟩ := affine_difference bare live hit total zero x n
  exact ⟨y,active_join opp (active_rev (affine_interchange bare live hit total sub))⟩

/-- Both forward and reverse agreement hold at every direction. -/
theorem affine_direction :
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    ∀ a x y u v k, add a x u → add a y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v) := by
  rintro add a x y u v k ⟨o,zero,l⟩ second
  have r := affine_exact bare live hit total (affine_origin bare live hit zero second)
  have edge := affine_interchange bare live hit total (active_join (active_rev l) r)
  exact pencil_agreement_all bare live (fun _ a _ _ => total a) k edge

/-- For a given difference, its silence is an exact test of agreement.
    This gives stability of agreement and then of individual entries. -/
theorem affine_agree (k : X) (nn : ¬ ¬ Contact.Agree Q k x y) : Contact.Agree Q k x y := by
  obtain ⟨i,j,ij⟩ := hit
  obtain ⟨o,_,_,zero,_⟩ := (bare i i j).mp ij
  obtain ⟨_,l⟩ := affine_difference bare live ⟨i,j,ij⟩ total zero x y
  have quiet := (stable_difference bare live k zero l).mp nn
  exact (pencil_agreement_all bare live (fun _ a _ _ => total a) k l).mpr
    (fun t kt => ⟨fun h => (quiet t kt h).elim,fun ot => (zero t ot).elim⟩)

theorem affine_contact (nn : ¬ ¬ Q x y) : Q x y := by
  rcases total y with blank|⟨z,yz⟩
  · exact (nn (fun xy => blank x (bare_symmetric bare x y xy))).elim
  have zy := bare_symmetric bare y z yz
  have eq := affine_agree (x:=x) (y:=z) bare live hit total y
    (fun no => nn (fun xy => no (bare_meeting_reading bare xy zy)))
  exact (eq y (.inl am_refl)).mpr zy

end

/-! ## RHPolarRead -/
section
variable {X : Type} {Q R S T A : X → X → Prop}
variable {x y v i j k z o e a b d p r t g h : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

omit ret in
/-- Transposition acts on the very same comparison family. -/
theorem polar_adj (r : SameViews Q R) : SameViews Q (fun a b => R b a) := by
  have sym := bare_symmetric bare
  exact views_reverse (views_congr (views_reverse (views_transpose r))
    (fun a b => ⟨sym b a,sym a b⟩))

omit ret in
theorem polar_quiet (zero : Origin Q x) (r : SameViews Q R) : ¬ R x y := by
  obtain ⟨t,ty⟩ := (views_paired (bare_symmetric bare) r).2.1.2.1 y
  exact fun h => zero t ((ty x).mpr h)

/-- The indicated row of every comparison reads precisely one direction. -/
theorem polar_read (ee : Q e i) (x y : X) :
    (∀ R, SameViews Q R → (R e x ↔ R e y)) ↔ Contact.Agree Q e x y := by
  have sym := bare_symmetric bare
  constructor
  · intro same
    have read {a b : X} (h : ∀ R, SameViews Q R → (R e a ↔ R e b))
        (t : X) (et : Contact.A Q e t) (at' : Q a t) : Q b t := by
      obtain ⟨R,r,name,_⟩ := pencil_transport bare ret ee et ⟨a,sym _ _ at'⟩
      exact sym _ _ ((name b).mp ((h R r).mp ((name a).mpr (sym _ _ at'))))
    exact fun t et => ⟨read same t et,read (fun R r => (same R r).symm) t et⟩
  intro equal R r
  have p := views_paired sym r
  obtain ⟨t,name⟩ := p.1.1 e
  have et := (p.1.2.2 name e).mp (.inl am_refl)
  exact ⟨fun h => (name y).mpr (sym _ _ ((equal t et).mp (sym _ _ ((name x).mp h)))),
         fun h => (name x).mpr (sym _ _ ((equal t et).mpr (sym _ _ ((name y).mp h))))⟩

/-- A row is detectable on the diagonal exactly when it has a contact. -/
theorem polar_diagonal_hit (x : X) :
    (∃ R, SameViews Q R ∧ R x x) ↔ ∃ t, Q x t := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  constructor
  · rintro ⟨R,r,rx⟩
    obtain ⟨t,tx⟩ := (views_paired sym r).2.1.2.1 x
    exact ⟨t,(tx x).mpr rx⟩
  rintro ⟨t,xt⟩
  obtain ⟨g,gg,dir⟩ := pencil_cover bare live xt
  exact (pencil_visible bare ret xt x).mp
    (pencil_move_hit bare live gg ((dir x).mpr (.inl am_refl)) xt ((dir g).mp (.inl am_refl)) gg)

/-- Arbitrary entries have values under double negation. This supplies
    intermediate witnesses only when proving a stable conclusion. -/
theorem polar_possible (ee : Q e e) (x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ¬ ¬ ∃ z, value x y z := by
  intro value no
  obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
  apply no
  refine ⟨o,(pencil_level_zero (bare_symmetric bare) zero e x y).mp ?_⟩
  rintro ⟨R,r,rx⟩
  obtain ⟨z,v,_⟩ := pencil_positive_value bare ret ee r rx
  exact no ⟨z,v⟩

variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

/-- In contrast to general entries, diagonal values are obtained
    directly from the status of their input. -/
theorem polar_norm (ee : Q e e) (x : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∃ z, value x x z ∧ (Origin Q z ↔ Origin Q x) := by
  intro value
  have sym := bare_symmetric bare
  rcases total x with blank|present
  · exact ⟨x,(pencil_level_zero sym blank e x x).mp
      (fun ⟨_,r,h⟩ => polar_quiet bare blank r h),Iff.rfl⟩
  obtain ⟨R,r,rx⟩ := (polar_diagonal_hit bare ret x).mpr present
  obtain ⟨z,v,rz,_⟩ := pencil_positive_value bare ret ee r rx
  exact ⟨z,v,fun zero => (polar_quiet bare zero (polar_adj bare r) rz).elim,
    fun zero => (polar_quiet bare zero r rx).elim⟩

theorem polar_stable (hit : ∃ i j, Q i j) (r : SameViews Q R)
    (nn : ¬ ¬ R x y) : R x y := by
  have sym := bare_symmetric bare
  obtain ⟨a,xa⟩ := (views_paired sym r).1.1 x
  exact (xa y).mpr (affine_contact bare (overlap_uniform_of_entry sym ret) hit total
    (fun no => nn (fun h => no ((xa y).mp h))))

end

/-! ## RHPolarAxis -/
section
variable {X : Type} {Q R S T A : X → X → Prop}
variable {x y v i j k z o e f a b c d p r t h l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live
variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

/-- Two independent additions preserve a common reading. -/
theorem polar_agree_sum (hit : ∃ i j, Q i j) (zero : Origin Q o)
    (xy : ActiveLink Q o x y z) (ab : ActiveLink Q o a b c)
    (xa : Contact.Agree Q k x a) (yb : Contact.Agree Q k y b) :
    Contact.Agree Q k z c := by
  obtain ⟨d,xb⟩ := affine_total bare live hit total zero x b
  have read := affine_direction bare live hit total
  exact affine_chain ((read x y b z d k ⟨o,zero,xy⟩ ⟨o,zero,xb⟩).mp yb)
    ((read b x a d c k ⟨o,zero,affine_interchange bare live hit total xb⟩ ⟨o,zero,affine_interchange bare live hit total ab⟩).mp xa)

/-- The polar direction is constant on each translate of the axis.
    In particular both sums and differences stay on the axis. -/
theorem polar_axis_link (ee : Q e e) (l : ActiveLink Q a b c d)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) (ec : Contact.A Q e c) :
    Contact.A Q e d := by
  obtain ⟨f,ff,_,back⟩ := overlap_perpendicular bare live ee
  have axis := overlap_polar bare (pencil_axis live (fun _ a _ _ => total a)) ff ee back
  have same : Contact.Agree Q f a b := fun t ft =>
    ⟨fun h => ((axis a).mp ea t ft h).elim,fun h => ((axis b).mp eb t ft h).elim⟩
  have read := (pencil_agreement_all bare live (fun _ a _ _ => total a) f l).mp same
  exact (axis d).mpr (fun t ft h => (axis c).mp ec t ft ((read t ft).mpr h))

omit bare live total in
theorem polar_zero_axis (zero : Origin Q o) (e : X) : Contact.A Q e o :=
  .inr (fun ⟨i,_,oi⟩ => zero i oi)

theorem polar_axis_sum (ee : Q e e) (zero : Origin Q o)
    (xy : ActiveLink Q o x y z) (ex : Contact.A Q e x) (ey : Contact.A Q e y) :
    Contact.A Q e z :=
  polar_axis_link bare live total ee xy (polar_zero_axis zero e) ex ey

omit total in
/-- If the two references share a test, it is possible to move
    any point to the direction of the test preserving either reading. -/
theorem polar_project (zero : Origin Q o) (kt : Q k t) (x : X) :
    ¬ ¬ ∃ p, Contact.A Q t p ∧ Contact.Agree Q k x p := by
  obtain ⟨j,jj,dir⟩ := pencil_cover bare live kt
  have active : ¬ (∀ a, Contact.A Q t a → ¬ Q j a) := by
    intro silent
    exact pencil_miss bare live jj silent (.inl am_refl)
      ((dir k).mpr (.inl am_refl)) (bare_symmetric bare _ _ kt)
  intro no
  apply stable_project bare live jj zero active x
  rintro ⟨p,tp,xp⟩
  exact no ⟨p,tp,fun a ka => xp a ((dir a).mpr ka)⟩

omit live in
/-- Stability of a whole matching cell, from stability of each entry. -/
theorem polar_match (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
    (hit : ∃ i j, Q i j)
    (nn : ¬ ¬ (∀ R, SameViews Q R → (R k x ↔ R e a))) :
    ∀ R, SameViews Q R → (R k x ↔ R e a) := by
  intro R r
  exact ⟨fun rx => polar_stable bare ret total hit r
    (fun no => nn (fun v => no ((v R r).mp rx))),
    fun ra => polar_stable bare ret total hit r
    (fun no => nn (fun v => no ((v R r).mpr ra)))⟩

end

/-! ## RHPolarBridge -/
section
variable {X : Type} {Q R S T A : X → X → Prop}
variable {x y u i j k z o e f a b c d p q r t w g h m : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret
variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

omit ret total in
theorem polar_across (kt : Q k t) (et : Q e t) (tp : Contact.A Q t p) :
    ∀ R, SameViews Q R → (R k p ↔ R e p) := by
  intro R r
  obtain ⟨b,pb⟩ := (views_paired (bare_symmetric bare) r).2.1.2.1 p
  have tb := ((views_paired (bare_symmetric bare) r).2.1.2.2 pb t).mpr tp
  exact (pb k).symm.trans ((bare_meeting_reading bare kt et b tb).trans (pb e))

/-- With a common test, move both additions to its direction.
    The points on the intermediate axis need only exist under
    double negation because the comparison to be proved is stable. -/
theorem polar_shared (zero : Origin Q o) (kt : Q k t) (et : Q e t)
    (xy : ActiveLink Q o x y z) (ab : ActiveLink Q o a b c)
    (xa : ∀ R, SameViews Q R → (R k x ↔ R e a))
    (yb : ∀ R, SameViews Q R → (R k y ↔ R e b)) :
    ∀ R, SameViews Q R → (R k z ↔ R e c) := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have hit : ∃ i j, Q i j := ⟨k,t,kt⟩
  apply polar_match bare total ret hit
  intro no
  apply polar_project bare live zero kt x
  rintro ⟨p,tp,xp⟩
  apply polar_project bare live zero kt y
  rintro ⟨q,tq,yq⟩
  obtain ⟨g,gg,dir⟩ := pencil_cover bare live (sym _ _ kt)
  obtain ⟨u,pq⟩ := affine_total bare live hit total zero p q
  have tu := (dir u).mp (polar_axis_sum bare live total gg zero pq
    ((dir p).mpr tp) ((dir q).mpr tq))
  have move {w a p : X} (h : ∀ R, SameViews Q R → (R k w ↔ R e a))
      (wp : Contact.Agree Q k w p) (tp : Contact.A Q t p) : Contact.Agree Q e a p :=
    (polar_read bare ret et a p).mp (fun R r => (h R r).symm.trans
      (((polar_read bare ret kt w p).mpr wp R r).trans (polar_across bare kt et tp R r)))
  have zu := polar_agree_sum bare live total hit zero xy pq xp yq
  have cu := polar_agree_sum bare live total hit zero ab pq (move xa xp tp) (move yb yq tq)
  exact no (fun R r => ((polar_read bare ret kt z u).mpr zu R r).trans
    ((polar_across bare kt et tu R r).trans ((polar_read bare ret et c u).mpr cu R r).symm))

/-- Live references either share a test, or a perpendicular
    intermediate reference shares tests with both under double negation. -/
theorem polar_transfer (zero : Origin Q o) (ee : Q e e) (ki : Q k i)
    (xy : ActiveLink Q o x y z) (ab : ActiveLink Q o a b c)
    (xa : ∀ R, SameViews Q R → (R k x ↔ R e a))
    (yb : ∀ R, SameViews Q R → (R k y ↔ R e b)) :
    ∀ R, SameViews Q R → (R k z ↔ R e c) := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  apply polar_match bare total ret ⟨e,e,ee⟩
  intro no
  have ek : Contact.A Q e k := .inr (fun ⟨_,et,kt⟩ =>
    no (polar_shared bare ret total zero kt et xy ab xa yb))
  obtain ⟨f,ff,off,_⟩ := overlap_perpendicular bare live ee
  have diff : ¬ Contact.A Q e f := fun ef => off f ef ff
  apply diff
  right
  rintro ⟨t,et,ft⟩
  obtain ⟨_,_,m,h⟩ := overlap_reach live sym ee ek ki
  apply diff
  refine local_incidence ((m.1.2.2 h f).mpr (local_incidence (Or.inr ?_)))
  rintro ⟨j,kj,fj⟩
  apply polar_possible bare ret ff x k
  rintro ⟨p,_,px⟩
  apply polar_possible bare ret ff y k
  rintro ⟨q,_,qy⟩
  obtain ⟨u,pq⟩ := affine_total bare live ⟨e,e,ee⟩ total zero p q
  have first := polar_shared bare ret total zero kj fj xy pq px qy
  have last := polar_shared bare ret total zero ft et pq ab
    (fun R r => (px R r).symm.trans (xa R r)) (fun R r => (qy R r).symm.trans (yb R r))
  exact no (fun R r => (first R r).trans (last R r))

/-- Additivity in the point argument, including a blank reference. -/
theorem polar_first (zero : Origin Q o) (ee : Q e e) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∀ k x y z a b c, ActiveLink Q o x y z → ActiveLink Q o a b c →
      value x k a → value y k b → value z k c := by
  intro value k x y z a b c xy ab xa yb
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  refine ⟨polar_axis_sum bare live total ee zero ab xa.1 yb.1,?_⟩
  rcases total k with blank|⟨i,ki⟩
  · have empty {u d : X} (h : value u k d) : Contact.Agree Q e d o :=
      (polar_read bare ret ee d o).mp (fun R r =>
        ⟨fun rd => (polar_quiet bare blank r ((h.2 R r).mpr rd)).elim,
         fun ro => (polar_quiet bare zero (polar_adj bare r) ro).elim⟩)
    have co := polar_agree_sum bare live total ⟨e,e,ee⟩ zero ab
      (z:=c) (c:=o) (fun _ _ => Iff.rfl) (empty xa) (empty yb)
    exact fun R r => ⟨fun h => (polar_quiet bare blank r h).elim,
      fun h => (polar_quiet bare zero (polar_adj bare r)
        (((polar_read bare ret ee c o).mpr co R r).mp h)).elim⟩
  exact polar_transfer bare ret total zero ee ki xy ab xa.2 yb.2

end

/-! ## RHPolarLocal -/
section
variable {X : Type} {Q S T A : X → X → Prop}
variable {x y u v i j k z o e f a b d p s t h : X}

/-- Test the second equality on the square of each unit axis.
    Both x and a lie on that same axis. In the empty case, testing
    just those columns suffices to prove the entire row blank. -/
theorem polar_local (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) ∧
    (∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) := by
  obtain ⟨hit,bare,read⟩ := given
  have sym := bare_symmetric bare
  have axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
    intro e x ee ex
    obtain ⟨T,t|zero,test⟩ := read e x ee ex
    · refine .inr ⟨T,t,?_⟩
      intro S s
      obtain ⟨a,ea,hit⟩ := overlap_hit sym ee (views_product sym t (views_product sym s t))
      exact ⟨a,(test S s a ea).mpr hit,hit⟩
    left
    have quiet : ∀ b, Contact.A Q e b → ¬ Q x b := by
      intro b eb xb
      obtain ⟨_,_,j,_,jb⟩ := (test Q (views_self Q) b eb).mp xb
      exact zero j b jb
    intro a xa
    obtain ⟨E,f,i,EE,Ee,fi,off⟩ := bare_cover bare ee
    obtain ⟨U,u|blank,all⟩ := read E e EE Ee
    · have v := views_product sym u (views_product sym (views_self Q) u)
      have hit := overlap_hit sym EE v
      obtain ⟨b,Eb,bhit⟩ := hit
      obtain ⟨_,_,p,move⟩ := overlap_move sym Ee u ⟨b,(all Q (views_self Q) b Eb).mpr bhit,bhit⟩
      have Ex := local_incidence ((p.1.2.2 move x).mpr (local_incidence ex))
      exact bare_active bare EE fi off (k:=e) (fun h => h e Ee ee) Ex xa quiet
    obtain ⟨_,_,j,_,je⟩ := (all Q (views_self Q) e Ee).mp ee
    exact blank j e je

  have live := overlap_populated axis
  have total := (affine_status bare live hit).mp (fun _ _ ee ex => overlap_axis_decide axis ee ex)
  exact ⟨⟨hit,bare,overlap_entry bare live⟩,fun x =>
    (total x).elim (fun h => .inr (fun ⟨i,xi⟩ => h i xi)) Or.inl⟩

/-- In the reverse implication, first establish the entire reading
    for each live axis row, then restrict to columns on its axis. -/
theorem polar_extend (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a))
    (rows : ∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) := by
  obtain ⟨hit,bare,ret⟩ := entries
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  refine ⟨hit,bare,?_⟩
  intro e x ee ex
  rcases rows x with ⟨i,xi⟩|blank
  · obtain ⟨T,t,all⟩ := live e x i ee ex xi
    exact ⟨T,.inl t,fun _ s a _ => overlap_full sym ex t all s a⟩
  refine ⟨fun _ _ => False,.inr (fun _ _ h => h),?_⟩
  intro S s a _
  exact ⟨fun h => (polar_quiet bare (fun i xi => blank ⟨i,xi⟩) s h).elim,
    fun ⟨_,_,_,_,h⟩ => h.elim⟩

end

/-! ## RHPolarPair -/
section
variable {X : Type} {Q R S T A : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w h : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret
variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

/-- Carry a scalar to another unit direction without choosing a map
    between the two axes. A single nonempty cell pins the transfer. -/
theorem polar_represent (ee : Q e e) (ff : Q f f) (ea : Contact.A Q e a) :
    ∃ b, Contact.A Q f b ∧ ∀ R, SameViews Q R → (R f b ↔ R e a) := by
  rcases total a with zero|⟨i,ai⟩
  · exact ⟨a,polar_zero_axis zero f,fun _ r =>
      ⟨fun h => (polar_quiet bare zero (polar_adj bare r) h).elim,
       fun h => (polar_quiet bare zero (polar_adj bare r) h).elim⟩⟩
  obtain ⟨R,r,ra⟩ := pencil_scalar_hit bare ret ee ea ai
  obtain ⟨b,fb,rb⟩ := overlap_hit (bare_symmetric bare) ff r
  exact ⟨b,fb,fun _ s =>
    ⟨fun sb => (pencil_cell_unique bare ret r s rb sb e a).mp ra,
     fun sa => (pencil_cell_unique bare ret r s ra sa f b).mp rb⟩⟩

omit total in
theorem polar_orthogonal (ff : Q f f)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) (r : SameViews Q R) : ¬ R a b := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have p := views_paired sym r
  obtain ⟨u,au⟩ := p.1.1 a
  exact fun h => pencil_miss bare live ff off ((p.1.2.2 au e).mp ea) fb ((au b).mp h)

/-- Realize two scalars and their sum using one point, evaluated on
    two perpendicular units and their sum. Only first-slot additivity
    enters this construction. -/
theorem polar_pair (zero : Origin Q o) (ee : Q e e) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∀ a b c, Contact.A Q e a → Contact.A Q e b → ActiveLink Q o a b c →
      ∃ f h d, ActiveLink Q o e f h ∧ value d e a ∧ value d f b ∧ value d h c := by
  intro value a b c ea eb ab
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  obtain ⟨f,ff,off,back⟩ := overlap_perpendicular bare live ee
  obtain ⟨q,fq,qb⟩ := polar_represent bare ret total ee ff eb
  obtain ⟨h,ef⟩ := affine_total bare live ⟨e,e,ee⟩ total zero e f
  obtain ⟨d,aq⟩ := affine_total bare live ⟨e,e,ee⟩ total zero a q
  have first := polar_first bare ret total zero ee
  have ae : value a e a := ⟨ea,fun _ _ => Iff.rfl⟩
  have qf : value q f b := ⟨eb,qb⟩
  have qe := (pencil_level_zero sym zero e q e).mp
    (fun ⟨_,r,h⟩ => polar_orthogonal bare ret ff off (.inl am_refl) fq r h)
  have af := (pencil_level_zero sym zero e a f).mp
    (fun ⟨_,r,h⟩ => polar_orthogonal bare ret ee back (.inl am_refl) ea r h)
  have right (x : X) : ActiveLink Q o x o x := fun _ _ => Iff.rfl
  have left (x : X) := affine_interchange bare live ⟨e,e,ee⟩ total (right x)
  refine ⟨f,h,d,ef,first e a q d a o a aq (right a) ae qe,
    first f a q d o b b aq (left b) af qf,?_⟩
  have ha : value a h a := by
    have ah : Contact.Agree Q e e h := by
      have quiet : Contact.Agree Q e o f := fun t et =>
        ⟨fun ot => (zero t ot).elim,fun ft => (off t et ft).elim⟩
      exact (affine_direction bare live ⟨e,e,ee⟩ total e o f e h e
        ⟨o,zero,right e⟩ ⟨o,zero,ef⟩).mp quiet
    have eq : ∀ R, SameViews Q R → (R e a ↔ R h a) := by
      intro R r
      obtain ⟨t,ta⟩ := (views_paired sym r).2.1.2.1 a
      exact (ta e).symm.trans ((ah t (((views_paired sym r).2.1.2.2 ta e).mpr ea)).trans (ta h))
    exact ⟨ea,fun _ r => (eq _ r).symm⟩
  have hq : value q h b := by
    have quiet : Contact.Agree Q f o e := fun t ft =>
      ⟨fun ot => (zero t ot).elim,fun et => (back t ft et).elim⟩
    have fh := (affine_direction bare live ⟨e,e,ee⟩ total f o e f h f
      ⟨o,zero,right f⟩ ⟨o,zero,affine_interchange bare live ⟨e,e,ee⟩ total ef⟩).mp quiet
    refine ⟨eb,?_⟩
    intro R r
    obtain ⟨t,tq⟩ := (views_paired sym r).2.1.2.1 q
    exact (tq h).symm.trans (((fh t (((views_paired sym r).2.1.2.2 tq f).mpr fq)).symm).trans
      ((tq f).trans (qb R r)))
  exact first h a q d a b c aq ab ha hq

/-- Transpose the two readings, add in the first slot on both
    sides of the comparison, then transpose back. This avoids
    postulating linearity of conjugation. -/
theorem polar_second (zero : Origin Q o) (ee : Q e e) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∀ k x y z a b c, ActiveLink Q o x y z → ActiveLink Q o a b c →
      value k x a → value k y b → value k z c := by
  intro value k x y z a b c xy ab xa yb
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  obtain ⟨f,h,d,ef,de,df,dh⟩ := polar_pair bare ret total zero ee a b c xa.1 yb.1 ab
  refine ⟨dh.1,polar_match bare total ret ⟨e,e,ee⟩ ?_⟩
  intro no
  apply polar_possible bare ret ee x k
  rintro ⟨u,xu⟩
  apply polar_possible bare ret ee y k
  rintro ⟨v,yv⟩
  obtain ⟨w,uv⟩ := affine_total bare live ⟨e,e,ee⟩ total zero u v
  have flip {i j p t : X} (a : value k i p) (b : value d j p)
      (c : value i k t) : value j d t :=
    ⟨c.1,fun _ r => (b.2 _ (polar_adj bare r)).trans
      (((a.2 _ (polar_adj bare r)).symm).trans (c.2 _ r))⟩
  have first := polar_first bare ret total zero ee
  have zw := first k x y z u v w xy uv xu yv
  have hw := first d e f h u v w ef uv (flip xa de xu) (flip yb df yv)
  exact no (fun R r => (zw.2 _ (polar_adj bare r)).trans
    ((hw.2 _ (polar_adj bare r)).symm.trans (dh.2 R r)))

end

/-! ## RHPolarCross -/
section
variable {X : Type} {Q R S T A : X → X → Prop}
variable {x y u v i j k z o e f a b c d p r t w h n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret
variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

/-- Subtract the two diagonal entries from the diagonal of the sum.
    The resulting row works simultaneously for every representation of
    both mixed entries. Neither mixed entry is required to exist. -/
theorem polar_cross (zero : Origin Q o) (ee : Q e e) (x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∃ h, Contact.A Q e h ∧ ∀ z w, value x y z → value y x w → ActiveLink Q o z w h := by
  intro value
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have hit : ∃ i j, Q i j := ⟨e,e,ee⟩
  have swap {i j k l : X} (h : ActiveLink Q i j k l) :=
    affine_interchange bare live hit total h
  obtain ⟨p,xy⟩ := affine_total bare live hit total zero x y
  obtain ⟨a,xx,_⟩ := polar_norm bare ret total ee x
  obtain ⟨b,yy,_⟩ := polar_norm bare ret total ee y
  obtain ⟨n,pp,_⟩ := polar_norm bare ret total ee p
  obtain ⟨d,nd⟩ := affine_difference bare live hit total zero n a
  obtain ⟨h,dh⟩ := affine_difference bare live hit total zero d b
  have ad := active_rev (projection_flip nd)
  have bh := active_rev (projection_flip dh)
  have axis {i j l : X} (ij : ActiveLink Q o i j l)
      (ei : Contact.A Q e i) (el : Contact.A Q e l) :=
    polar_axis_link bare live total ee (active_rev (swap ij)) ei el
      (polar_zero_axis zero e)
  have ed := axis (swap ad) xx.1 pp.1
  refine ⟨h,axis (swap bh) yy.1 ed,?_⟩
  intro z w zx wy
  obtain ⟨u,aw⟩ := affine_total bare live hit total zero a w
  obtain ⟨v,zb⟩ := affine_total bare live hit total zero z b
  obtain ⟨r,ur⟩ := affine_total bare live hit total zero u v
  have first := polar_first bare ret total zero ee
  have pr := polar_second bare ret total zero ee p x y p u v r xy ur
    (first x x y p a w u xy aw xx wy) (first y x y p z b v xy zb zx yy)
  have rn := pencil_value_unique bare ret ee p p r n pr pp
  have un := active_join ur (affine_exact bare live hit total (affine_rename bare live hit am_refl rn))
  have wd := swap (active_join (active_rev aw) (swap ad))
  have wo := swap (active_join wd (active_rev (swap un)))
  have hz := swap (active_join (active_rev (swap bh)) (swap zb))
  exact swap (projection_flip (active_join wo (active_rev hz)))

/-- Orthogonal nonblank inputs cannot have opposite squared norms. -/
theorem polar_nonnull (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t) (ex : Contact.A Q e x)
    (neg : ActiveLink Q o e n o) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ¬ value x x n := by
  intro value xx
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have hit : ∃ i j, Q i j := ⟨e,e,ee⟩
  have xf := (pencil_level_zero sym zero e x f).mp
    (fun ⟨_,r,h⟩ => polar_orthogonal bare ret ff off ex (.inl am_refl) (polar_adj bare r) h)
  have fx := (pencil_level_zero sym zero e f x).mp
    (fun ⟨_,r,h⟩ => polar_orthogonal bare ret ff off ex (.inl am_refl) r h)
  obtain ⟨p,fxp⟩ := affine_total bare live hit total zero f x
  have first := polar_first bare ret total zero ee
  have pf := first f f x p e o e fxp (fun _ _ => Iff.rfl)
    ((pencil_level_one bare ret ee f f).mp ff) xf
  have px := first x f x p o n n fxp
    (affine_interchange bare live hit total (a:=o) (b:=n) (c:=o) (d:=n)
      (fun _ _ => Iff.rfl)) fx xx
  have pp := polar_second bare ret total zero ee p f x p e n o fxp neg pf px
  obtain ⟨z,norm,nz⟩ := polar_norm bare ret total ee p
  have zo := pencil_value_unique bare ret ee p p z o norm pp
  have blank := nz.mp (fun i zi => zero i ((zo i).mp zi))
  exact blank f (sym _ _ ((pencil_level_one bare ret ee p f).mpr pf))

end

/-! ## RHPolarAction -/
section
variable {X : Type} {Q R S T A : X → X → Prop}
variable {x y u v i k z o e f a b d p r s t h m n : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

omit ret in
theorem polar_column (r : SameViews Q R)
    (xu : ∀ t, S x t ↔ Q u t) (y : X) :
    ReadThrough Q R (fun a b => S b a) y x ↔ R y u := by
  have sym := bare_symmetric bare
  exact views_through_column r (fun a => (Iff.intro (sym a u) (sym u a)).trans (xu a).symm)

/-- Scaling the first argument scales the reading by the same action.
    Scaling the other argument uses the transpose. -/
theorem polar_actions {e : X} (t : SameViews Q T) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    (∀ x y z u a, value x y z → (∀ i, T x i ↔ Q u i) →
      (∀ i, T z i ↔ Q a i) → value u y a) ∧
    (∀ x y z v b, value x y z → (∀ i, T y i ↔ Q v i) →
      (∀ i, T i z ↔ Q b i) → value x v b) := by
  intro value
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have adj := polar_adj bare t
  constructor
  · intro x y z u a h xu za
    refine ⟨((views_paired sym t).1.2.2 za e).mp h.1,?_⟩
    intro R r
    exact (polar_column (S:=T) bare r xu y).symm.trans
      ((h.2 _ (views_product sym r adj)).trans (polar_column (S:=T) bare r za e))
  intro x y z v b h yv zb
  refine ⟨((views_paired sym adj).1.2.2 zb e).mp h.1,?_⟩
  intro R r
  exact (views_through r yv).symm.trans
    ((h.2 _ (views_product sym t r)).trans
      ((overlap_commute live bare t r e z).trans (polar_column (S:=fun a b => T b a) bare r zb e)))

omit ret in
theorem polar_commuting (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (r : SameViews Q R) (s : SameViews Q S)
    (ex : ∀ i, R e i ↔ Q x i) (ea : ∀ i, S e i ↔ Q a i)
    (xu : ∀ i, S x i ↔ Q u i) : ∀ i, R a i ↔ Q u i :=
  fun i => (views_through r ea).symm.trans
    ((overlap_commute live bare s r e i).trans ((views_through s ex).trans (xu i)))

variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

/-- A square root of the opposite action cannot agree with its
    transpose even at the reference. Otherwise the image of the
    reference would cancel the squared norm of a perpendicular unit. -/
theorem polar_distinct (zero : Origin Q o) (ee : Q e e) :
    ∃ T, SameViews Q T ∧ ∃ m n, (∀ i, T e i ↔ Q m i) ∧ (∀ i, T i e ↔ Q n i) ∧
      ¬ Contact.Row Q m n := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  obtain ⟨f,ff,off,_⟩ := overlap_perpendicular bare live ee
  obtain ⟨a,neg,nz,_⟩ := projection_opposite bare zero ee
  have ea := polar_axis_link bare live total ee (projection_flip neg)
    (.inl am_refl) (polar_zero_axis zero e) (polar_zero_axis zero e)
  obtain ⟨R,r,ea',_⟩ := pencil_transport bare ret ee ea ((total a).resolve_left nz)
  obtain ⟨T,t,sq⟩ := pencil_square bare ret ee r
  have p := views_paired sym t
  obtain ⟨m,em⟩ := p.1.1 e
  obtain ⟨n,en⟩ := (views_paired sym (polar_adj bare t)).1.1 e
  refine ⟨T,t,m,n,em,en,?_⟩
  intro mn
  have ma : ∀ i, T m i ↔ Q a i :=
    fun i => (views_through t em).symm.trans ((sq e i).symm.trans (ea' i))
  have act := polar_actions (e:=e) bare ret t
  have v := act.2 e e e m m ((pencil_level_one bare ret ee e e).mp ee) em
    (fun i => (en i).trans (mn i).symm)
  exact polar_nonnull bare ret total zero ee ff off ((p.1.2.2 em e).mp (.inl am_refl)) neg
    (act.1 e m m m a v em ma)

end

/-! ## RHPolarDifference -/
section
variable {X : Type} {Q R S T H G A : X → X → Prop}
variable {x y u v i j k z o e a b c d p q r s t w g h m n l : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret
variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

omit ret in
/-- Any admissible action preserves every link, including a blank
    second argument. Arbitrary output names may be used. -/
theorem polar_motion (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (hit : ∃ i j, Q i j) (p : Contact.Paired Q H G)
    (ax : H a x) (by' : H b y) (cu : H c u) (dv : H d v)
    (l : ActiveLink Q a b c d) : ActiveLink Q x y u v :=
  affine_motion_images p cu dv l (fun _ _ ai bj =>
    affine_exact bare live hit total (affine_rename bare live hit
      (affine_motion_row p ax ai) (affine_motion_row p by' bj)))

omit ret total in
theorem polar_fixed_zero (zero : Origin Q o) (r : SameViews Q R) :
    ∀ i, R o i ↔ Q o i :=
  fun i => ⟨fun h => (polar_quiet bare zero r h).elim,fun h => (zero i h).elim⟩

/-- Subtract the two actions at the unit. Transport this one
    difference to every scalar by commutation with its action. -/
theorem polar_delta (zero : Origin Q o) (ee : Q e e) (t : SameViews Q T)
    (em : ∀ i, T e i ↔ Q m i) (en : ∀ i, T i e ↔ Q n i)
    (diff : ¬ Contact.Row Q m n) :
    ∃ D, SameViews Q D ∧ ∀ z u v w, Contact.A Q e z →
      (∀ i, T z i ↔ Q u i) → (∀ i, T i z ↔ Q v i) → (∀ i, D z i ↔ Q w i) →
      ActiveLink Q u v w o := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have hit : ∃ i j, Q i j := ⟨e,e,ee⟩
  have adj := polar_adj bare t
  obtain ⟨d,mn⟩ := affine_difference bare live hit total zero m n
  have ed := polar_axis_link bare live total ee (projection_flip mn)
    (((views_paired sym adj).1.2.2 en e).mp (.inl am_refl))
    (((views_paired sym t).1.2.2 em e).mp (.inl am_refl)) (polar_zero_axis zero e)
  obtain ⟨D,s,sd,_⟩ := pencil_transport bare ret ee ed
    ((total d).resolve_left (fun h => diff ((projection_zero bare zero mn).mp h)))
  refine ⟨D,s,?_⟩
  intro z u v w ez zu zv zw
  rcases total z with blank|present
  · have row {S : X → X → Prop} {a : X} (r : SameViews Q S) (za : ∀ i, S z i ↔ Q a i) :
        Contact.Row Q a o :=
      fun i => ⟨fun h => (polar_quiet bare blank r ((za i).mpr h)).elim,
        fun h => (zero i h).elim⟩
    exact affine_exact bare live hit total (affine_diagonals bare live hit
      (am_trans (row t zu) (am_rev (row adj zv))) (row s zw))
  obtain ⟨R,r,rz,_⟩ := pencil_transport bare ret ee ez present
  exact polar_motion bare total live hit (views_paired sym r)
    (polar_commuting bare live r t rz em zu)
    (polar_commuting bare live r adj rz en zv)
    (polar_commuting bare live r s rz sd zw) (polar_fixed_zero bare zero r) mn

/-- Polarization. Taking the difference of two cross terms
    cancels the reversed mixed entry. The remaining coefficient is
    invertible since the two actions differ on the unit. -/
theorem polar_compute (zero : Origin Q o) (ee : Q e e) (x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∃ z, value x y z := by
  intro value
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have hit : ∃ i j, Q i j := ⟨e,e,ee⟩
  have swap {i j k l : X} (h : ActiveLink Q i j k l) :=
    affine_interchange bare live hit total h
  obtain ⟨T,t,m,n,em,en,diff⟩ := polar_distinct bare ret total zero ee
  obtain ⟨D,s,delta⟩ := polar_delta bare ret total zero ee t em en diff
  have p := views_paired sym t
  have q := views_paired sym s
  obtain ⟨a,ya⟩ := p.1.1 y
  obtain ⟨h,eh,cross⟩ := polar_cross bare ret total zero ee x y
  obtain ⟨j,ej,other⟩ := polar_cross bare ret total zero ee x a
  obtain ⟨b,hb⟩ := p.1.1 h
  obtain ⟨c,bc⟩ := affine_difference bare live hit total zero b j
  obtain ⟨z,zc⟩ := q.1.2.1 c
  have ec := polar_axis_link bare live total ee (projection_flip bc)
    ej ((p.1.2.2 hb e).mp eh) (polar_zero_axis zero e)
  refine ⟨z,(q.1.2.2 zc e).mpr ec,polar_match bare total ret hit ?_⟩
  intro no
  apply polar_possible bare ret ee x y
  rintro ⟨i,xi⟩
  apply polar_possible bare ret ee y x
  rintro ⟨w,yw⟩
  obtain ⟨u,iu⟩ := p.1.1 i
  obtain ⟨v,iv⟩ := (views_paired sym (polar_adj bare t)).1.1 i
  obtain ⟨g,wg⟩ := p.1.1 w
  obtain ⟨l,il⟩ := q.1.1 i
  have act := polar_actions (e:=e) bare ret t
  have vj := other v g (act.2 x y i a v xi ya iv) (act.1 y x w a g yw ya wg)
  have ub := polar_motion bare total live hit p (polar_fixed_zero bare zero t)
    iu wg hb (cross i w xi yw)
  have bj := swap (active_join (active_rev (swap ub)) (swap vj))
  have lc := projection_unique bare (active_join (active_rev bj) (delta i u v l xi.1 iu iv il)) bc
  have iz : Contact.Row Q i z := by
    intro r
    obtain ⟨k,rk⟩ := q.2.1.1 r
    exact (q.2.2 il rk).trans ((lc k).trans (q.2.2 zc rk).symm)
  exact no (fun R r => (xi.2 R r).trans ((polar_read bare ret ee i z).mpr (fun t _ => iz t) R r))

end

/-! ## RHPolarReturn -/
section
variable {X : Type} {Q R S T A : X → X → Prop}
variable {x y v i j k z o e a b d t w h : X}

/-- The only decision here is whether an individual row is inhabited.
    In particular no comparison between two units is an argument. -/
theorem polar_values (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a))
    (rows : ∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) :
    ∀ e, Q e e →
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    (∀ x y, ∃ z, value x y z ∧ ∀ w, value x y w → Contact.Row Q z w) ∧
    (∀ x, ∃ z, value x x z ∧ (Origin Q z ↔ Origin Q x)) ∧
    (∀ x, ∃ z, Contact.A Q e z ∧ Contact.Agree Q e x z) ∧
    (∀ x y, (∃ R, SameViews Q R ∧ R y x) ∨ ¬ ∃ R, SameViews Q R ∧ R y x) := by
  obtain ⟨_,bare,ret⟩ := entries
  have total : ∀ x, Origin Q x ∨ ∃ t, Q x t := fun x =>
    (rows x).elim Or.inr (fun no => .inl (fun i h => no ⟨i,h⟩))
  intro e ee value
  obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
  have get := polar_compute bare ret total zero ee
  refine ⟨?_,polar_norm bare ret total ee,?_,?_⟩
  · intro x y
    obtain ⟨z,v⟩ := get x y
    exact ⟨z,v,fun w => pencil_value_unique bare ret ee x y z w v⟩
  · intro x
    obtain ⟨z,v⟩ := get x e
    exact ⟨z,(affine_value bare ret ee x z).mp v⟩
  intro x y
  obtain ⟨z,v⟩ := get x y
  exact (pencil_value_iff bare ret ee x y).mpr ⟨z,v,total z⟩

/-- The forward implication uses polarization before invoking the
    previously established return criterion. -/
theorem polar_forward (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a))
    (rows : ∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a := by
  obtain ⟨e,_,ee,_⟩ := bare_unit entries.2.1 entries.1
  exact stable_full_iff.mpr ⟨entries,e,ee,fun k _ =>
    (polar_values entries rows e ee).2.2.2 e k⟩

theorem polar_reverse (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) ∧
    (∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) := by
  obtain ⟨entries,all⟩ := stable_full_read given
  have total := (affine_all_units entries).mp (fun _ ee =>
    ((affine_axis entries.2.1 entries.2.2 ee).mpr (all _ ee)).1)
  exact ⟨entries,fun x => (total x).elim
    (fun h => .inr (fun ⟨i,xi⟩ => h i xi)) Or.inl⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
