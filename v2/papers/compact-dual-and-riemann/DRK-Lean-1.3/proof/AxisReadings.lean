import JointProjections

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

/-! ## RHTableVisible -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k m p q r s t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

theorem table_common (eq : ∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) :
    ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y := by
  intro x y
  obtain ⟨k,i,_,ki,_,same⟩ := eq x y
  exact ⟨k,i,ki,same⟩

/-- One negative entry yields a blank. A live nonunit report
    first gives disjoint rows, whose common reading is blank. -/
theorem table_blank (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t))
    (eq : ∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) : ∃ o, Origin Q o := by
  obtain ⟨_,ee,point,resolve,_⟩ := reread_recover h
  obtain ⟨k,_,j,_,miss,_⟩ := eq e e
  obtain ⟨sym,_,whole⟩ := self_return_iff.mp h.1
  obtain ⟨a,r⟩ := ((raw_whole sym ee).mp whole).2 k j
  rcases reach_cases point resolve a with z|⟨i,ai⟩
  · exact ⟨a,z⟩
  rcases r.1 with ae|off
  · exact (miss ((raw_contact sym ee whole k j).mpr
      (reread_rename sym ee ((raw_whole sym ee).mp whole).1 r ae))).elim
  exact single_blank ⟨e,a,e,i,ee,ai,off⟩ resolve (table_common eq)

/-- Equalities on a degenerate rectangle rule out a live point
    invisible to both axes. No disjoint pair is assumed. -/
theorem table_visible (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (ee : Q e e) (zero : Origin Q o) (rect : ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y))
    (fs : Q f s) (quiet : ∀ t, Contact.A Q e t → ¬ Q f t) :
    ∀ x t, Q x t → (∀ b, Contact.A Q f b → ¬ Q x b) →
      (∀ b, Contact.A Q e b → ¬ Q x b) → False := by
  intro x t xt no miss
  apply reach_off sym flat reg target xt miss (.inl am_refl) (.inl am_refl) xt ee
  right
  rintro ⟨k,xk,ek⟩
  have xf : Contact.Agree Q f o x := fun b fb =>
    ⟨fun ob => (zero b ob).elim,fun xb => (no b fb xb).elim⟩
  have xe : Contact.Match Q e o e x := by
    intro H G p u v eu ev
    exact ⟨fun uo => (zero u (sym _ _ uo)).elim,fun vx =>
      (miss v ((p.1.2.2 ev e).mp (.inl am_refl)) (sym _ _ vx)).elim⟩
  have m : Contact.Match Q e o k o := (reread_null sym zero zero (a:=e) (e:=k)).2.1
  have same := (rect f s fs quiet e k o o o o o x ee (sym _ _ ek)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) xf (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) raw_self m).mp xe
  exact zero e (sym _ _ ((same Eq Eq (repeat_paired.mpr (sc_refl Q)) e k rfl rfl).mpr
    (sym _ _ xk)))

/-- A self-contact at the joint point would identify a positive
    reading with the blank on the opposite edge of the rectangle. -/
theorem table_diagonal (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (rect : ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y))
    (quiet : ∀ t, Contact.A Q e t → ¬ Q f t)
    (fe : ∀ t, Contact.A Q f t → ¬ Q e t)
    (ff : Q f f) (de : Q d e) (df : Q d f) : ¬ Q d d := by
  intro dd
  have eo : Contact.Agree Q f e o := fun b fb =>
    ⟨fun eb => (fe b fb eb).elim,fun ob => (zero b ob).elim⟩
  have of' : Contact.Agree Q e o f := fun b eb =>
    ⟨fun ob => (zero b ob).elim,fun fb => (quiet b eb fb).elim⟩
  have ed := (frame_directional sym).mpr (rb_shift_meet sym ee de)
  have fd := (frame_directional sym).mpr (rb_shift_meet sym df ff)
  have one := ((raw_contact sym ee whole d e).mp de).2.1
  have two := raw_chain ((raw_contact sym ee whole d d).mp dd).2.1 (raw_flip one)
  have blank : Contact.Match Q d o e o := (reread_null sym zero zero).2.1
  have impossible := (rect f f ff quiet d d e o d f e o de de eo fd eo ed of' one two).mp blank
  exact zero d (sym _ _ ((impossible Eq Eq (repeat_paired.mpr (sc_refl Q)) d d rfl rfl).mp df))

end

/-! ## RHRecenterDirection -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i j k p q r s t u v x y z : X}
variable {h : X}
variable {A B H G : X → X → Prop}

/-- Silence on a direction makes all its points agree transversely.
    Only the first reading rule is used. -/
theorem recenter_silent (back : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) :
    ∀ k f i, Q f i → (∀ t, Contact.A Q k t → ¬ Q f t) →
      ∀ a b, Contact.A Q k a → Contact.A Q k b → Contact.Agree Q f a b := by
  obtain ⟨cells,fixed,quiet,_⟩ := table_recover back
  obtain ⟨sym,_,_,_,carry,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  intro k f i fi off a b ka kb j fj
  have neg {r : X} (kr : Contact.A Q k r) :=
    reach_quiet sym (pivot_flat sym carry) (pivot_transfer carry) fi off fj kr
  exact ⟨fun h => (neg ka (sym _ _ h)).elim,fun h => (neg kb (sym _ _ h)).elim⟩

/-- A pair ending in a blank can return to a pair ending in a live
    row only if that pair has a nonconstant common reading direction. -/
theorem recenter_live (silent : ∀ k f i, Q f i → (∀ t, Contact.A Q k t → ¬ Q f t) →
      ∀ a b, Contact.A Q k a → Contact.A Q k b → Contact.Agree Q f a b)
    (yt : Q y t) (zero : Origin Q o) (h : PairLink Q x y a o) :
    ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y := by
  let B := fun r s => Origin Q s ∨ ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k r s
  have good : B x y ↔ B a o := by
    apply h
    intro e _ f i fi off k r s p q _ rs ep eq _ _
    have miss := off e (.inl am_refl)
    exact ⟨fun _ => .inr ⟨f,i,e,fi,miss,silent e f i fi off p q ep eq⟩,
      fun _ => .inr ⟨f,i,e,fi,miss,rs⟩⟩
  exact (good.mpr (.inl zero)).resolve_left (fun z => z t yt)

theorem recenter_common (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y := by
  obtain ⟨back,ret⟩ := h
  obtain ⟨cells,fixed,quiet,_⟩ := table_recover back
  obtain ⟨sym,ee,point,resolve,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  have live (u v t : X) (vt : Q v t) : ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k u v := by
    obtain ⟨_,_,zero,link⟩ := (recenter_split.mp ret).1 u v t vt
    exact recenter_live (recenter_silent back) vt zero link
  intro x y
  rcases reach_cases point resolve y with zy|⟨t,yt⟩
  · rcases reach_cases point resolve x with zx|⟨s,xs⟩
    · exact ⟨e,e,x,ee,fun ex => zx e (sym _ _ ex),fun i _ =>
        ⟨fun h => (zx i h).elim,fun h => (zy i h).elim⟩⟩
    obtain ⟨k,i,j,ki,miss,same⟩ := live y x s xs
    exact ⟨k,i,j,ki,miss,fun t kt => (same t kt).symm⟩
  exact live x y t yt

/-- The positive half of unit return needs no consistency test
    beyond the first reading rule and a common direction. -/
theorem recenter_positive (back : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a))
    (common : ∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) (hit : Q e b) :
    ProjectionLink Q e a e a b := by
  obtain ⟨cells,fixed,quiet,_⟩ := table_recover back
  have first := And.intro cells (And.intro fixed quiet)
  obtain ⟨sym,ee,_,_,carry,_⟩ := reread_recover first
  obtain ⟨o,zero⟩ := table_blank first common
  obtain ⟨f,s,fs,same⟩ := table_common common e o
  have fe (i : X) (fi : Contact.A Q f i) (ei : Q e i) := zero i ((same i fi).mp ei)
  have off (t : X) (et : Contact.A Q e t) (ft : Q f t) :=
    reach_quiet sym (pivot_flat sym carry) (pivot_transfer carry) ee fe et
      (.inl am_refl) (sym _ _ ft)
  have row := ge_touch (frame_direction.mp eb) ee (sym _ _ hit)
  exact transit_edge fs off ee (recenter_silent back e f s fs off a e ea (.inl am_refl))
    ea eb (fun _ _ => Iff.rfl) (fun i _ => row i)

end

/-! ## RHWeaveAxis -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e a b c d i j k l m p q s t u v w x y z : X}
variable {h : X}
variable {A : X → X → Prop}

theorem weave_active (xs : Q x s) (path : ContactPath Q e a x u) : ∃ t, Q a t := by
  rcases path.2 with ⟨blank,_⟩|⟨_,_,⟨_,_,t,_,_,_,hit,_⟩,_⟩
  · exact (blank s xs).elim
  exact ⟨t,hit⟩

theorem weave_shorten (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t)
    (ee : Q e e) (check : ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) :
    ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e := by
  intro a b x u w z ea eb xu ue xw wz
  rcases cases u with blank|⟨j,uj⟩
  · exact (inward_blank ue blank e ee).elim
  obtain ⟨k,bk⟩ := weave_active uj ue
  rcases cases x with blank|⟨i,xi⟩
  · exact (inward_blank xu blank j uj).elim
  obtain ⟨l,al⟩ := weave_active xi xu
  exact check a b x u w z (weave_mark flat reg ee al ea) (weave_mark flat reg ee bk eb)
    xu ue xw wz

/-- For any live x along e there is a parameter returning x to e.
    Read the path with parameters x,e backwards. -/
theorem weave_to_unit (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (ex : Contact.A Q e x) (xt : Q x t) :
    ∃ b i, Contact.A Q e b ∧ Q b i ∧ ContactPath Q e b x e := by
  obtain ⟨b,h⟩ := cover _ _ _ _ xt ee (local_incidence ex) e
  obtain ⟨i,bi⟩ := single_live h ee
  exact ⟨b,i,(h.1 e).mp (.inl am_refl),bi,weave_reverse flat xt ee (local_incidence ex) ee h⟩

/-- Compare two routes to u. Follow their common output by a
    return to e. In the exchanged order the two results share
    column e. Reading this comparison backwards pins the parameters. -/
theorem weave_parameter (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (check : ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e)
    (ea : Contact.A Q e a) (ai : Q a i) (eb : Contact.A Q e b) (bj : Q b j)
    (ex : Contact.A Q e x) (xt : Q x t)
    (p : ContactPath Q e a x u) (q : ContactPath Q e b x u) : Contact.Row Q a b := by
  obtain ⟨s,us⟩ := single_live p xt
  obtain ⟨c,k,ec,ck,ue⟩ := weave_to_unit flat cover ee ((p.1 e).mp ex) us
  obtain ⟨w,xw⟩ := cover _ _ _ _ ee ck ec x
  obtain ⟨h,wh⟩ := single_live xw xt
  obtain ⟨l,wl⟩ := cover _ _ _ _ ee ai ea w
  obtain ⟨m,d,md,wm,lm⟩ := weave_route sym flat reg eb bj wh wl
  have le := check _ _ _ _ _ _ ea ec p ue xw wl
  have me := check _ _ _ _ _ _ eb ec q ue xw wm
  have same := ge_touch (frame_direction.mp ((lm.1 l).mp (.inl am_refl))) le me
  have ab := (flat _ _ _ _ ee ai ea b).mp eb
  have back := weave_reverse flat ai bj ab le lm
  exact incidence_unique sym (repeat_paired.mpr (sc_refl Q)) rfl rfl (echo_name (am_rev same) back)

/-- Exchange forces output uniqueness on the unit direction.
    No middle point or square root has been assumed. -/
theorem weave_axis (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (check : ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) :
    ∀ a i x t u v, Contact.A Q e a → Q a i → Contact.A Q e x → Q x t →
      ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v := by
  intro a i x t u v ea ai ex xt xu xv
  obtain ⟨j,vj⟩ := single_live xv xt
  obtain ⟨b,k,eb,bk,xv',uv⟩ :=
    weave_lift sym flat reg ee ai ea xt vj ((xv.1 x).mp (.inl am_refl)) xu
  have same := weave_parameter sym flat reg cover ee check ea ai eb bk ex xt xv xv'
  exact incidence_unique sym (repeat_paired.mpr (sc_refl Q)) rfl rfl (echo_name (am_rev same) uv)

end

/-! ## RHWeavePair -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e a b i j k m n p q r s t u v w x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- The return path and its reverse fix the unit in both orders.
    This yields a two-sided comparison, including the inverse law
    for the columns. It requires no square root of the return. -/
theorem weave_pair (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (p : KeepsShared Q e a) (q : KeepsShared Q e b)
    (ea : ContactPath Q e a e a) (back : ContactPath Q e b a e)
    (eb : ContactPath Q e b e b) (forth : ContactPath Q e a b e) :
    Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a) := by
  have m := shared_send sym p
  have n := shared_send sym q
  have left := inward_both sym ee p.1 (inward_chain m n) ⟨a,ea,back⟩
  have right := inward_both sym ee p.1 (inward_chain n m) ⟨b,eb,forth⟩
  refine ⟨⟨m.1,?_,fun h => h.1⟩,⟨m.2.1,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨y,xy⟩ := n.1 x
    obtain ⟨z,yz⟩ := m.1 y
    exact ⟨y,inward_name yz (am_rev (right.1 ⟨y,xy,yz⟩))⟩
  · intro x
    obtain ⟨y,xy⟩ := n.2.1 x
    obtain ⟨z,yz⟩ := m.2.1 y
    exact ⟨y,shared_name sym yz (am_rev (right.2 ⟨y,xy,yz⟩))⟩
  · intro x y xy k
    refine ⟨xy.1 k,?_⟩
    intro ky
    obtain ⟨z,yz⟩ := n.2.1 y
    exact frame_direction.mpr (am_along (frame_direction.mp (yz.1 k ky))
      (am_rev (left.2 ⟨y,xy,yz⟩)))
  intro x y u v xu yv
  refine ⟨m.2.2.2.2 xu yv,?_⟩
  intro uv
  obtain ⟨r,ur⟩ := n.1 u
  obtain ⟨s,vs⟩ := n.2.1 v
  have xs := (left.1 ⟨u,xu,ur⟩ s).mpr (n.2.2.2.2 ur vs uv)
  exact (rw_column sym (left.2 ⟨v,yv,vs⟩)).mpr xs

/-- Exchange at the unit supplies the opposite order of a return. -/
theorem weave_inverse (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (check : ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e)
    (keep : ∀ a i, Contact.A Q e a → Q a i → KeepsShared Q e a)
    (ea : Contact.A Q e a) (ai : Q a i) :
    Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a) := by
  obtain ⟨b,j,eb,bj,back⟩ := weave_to_unit flat cover ee ea ai
  have p := keep a i ea ai
  have q := keep b j eb bj
  have first := weave_mark flat reg ee ai ea
  have next := weave_mark flat reg ee bj eb
  obtain ⟨v,bv⟩ := p.1 b
  have ve := check _ _ _ _ _ _ ea eb first back next bv
  have row := ge_touch (frame_direction.mp ((bv.1 e).mp eb)) ee ve
  exact weave_pair sym ee p q first back next (inward_name bv (am_rev row))

/-- Every live aligned pair admits a comparison of the entire
    table. Both slots can be written directly as point paths. -/
theorem weave_pairs (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (check : ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e)
    (keep : ∀ a i, Contact.A Q e a → Q a i → KeepsShared Q e a) :
    ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b) := by
  intro k a t i kt ai ka
  obtain ⟨b,eb⟩ := cover _ _ _ _ kt ai ka e
  obtain ⟨j,bj⟩ := single_live eb ee
  have ka' := weave_reverse flat kt ai ka ee eb
  have p := weave_inverse sym flat reg cover ee check keep ((eb.1 e).mp (.inl am_refl)) bj
  obtain ⟨v,kv⟩ := p.2.1.1 k
  exact ⟨v,incidence_pair sym (weave_id cover kt) p ka' kv⟩

end

/-! ## RHWeaveRebase -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b i j k l r s t u v w x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- A unique image row determines the corresponding shared tests. -/
theorem weave_keep (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e) (unique : ∀ a i, Contact.A Q e a → Q a i → ∀ x u v, ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v) :
    ∀ a i, Contact.A Q e a → Q a i → KeepsShared Q e a := by
  intro a i ea ai
  exact ⟨cover _ _ _ _ ee ai ea,fun _ _ _ _ _ =>
    single_shared sym resolve (pivot_flat sym carry) (pivot_transfer carry)
      (pivot_keep carry (unique a i ea ai)) ea ai⟩

/-- An arbitrary change of live parameters gives the same paths
    as a change based at e. No repeated step has been used. -/
theorem weave_rebase (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e) (keep : ∀ a i, Contact.A Q e a → Q a i → KeepsShared Q e a)
    (kt : Q k t) (ai : Q a i) (ka : Contact.A Q k a) :
    ∃ b j, Contact.A Q e b ∧ Q b j ∧
      ∀ x u, ContactPath Q k a x u ↔ ContactPath Q e b x u := by
  obtain ⟨b,eb⟩ := cover _ _ _ _ kt ai ka e
  obtain ⟨j,bj⟩ := single_live eb ee
  have line := (eb.1 e).mp (.inl am_refl)
  have ka' := weave_reverse flat kt ai ka ee eb
  exact ⟨b,j,line,bj,normalize_rebase sym (weave_id cover kt) (keep b j line bj) ka'⟩

theorem weave_all (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e) (unique : ∀ a i, Contact.A Q e a → Q a i → ∀ x u v, ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v) :
    ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
    ∀ x u v, ContactPath Q k a x u → ContactPath Q k a x v → Contact.Row Q u v := by
  intro k a t i kt ai ka x u v xu xv
  obtain ⟨b,j,eb,bj,h⟩ := weave_rebase sym (pivot_flat sym carry) cover ee
    (weave_keep sym resolve carry cover ee unique) kt ai ka
  exact unique _ _ eb bj _ _ _ ((h x u).mp xu) ((h x v).mp xv)

/-- With functional paths at e, the final comparison of exchange
    can be read through any intermediate point. -/
theorem weave_insert (sym : ∀ x y, Q x y → Q y x)
    (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e) (keep : ∀ a i, Contact.A Q e a → Q a i → KeepsShared Q e a)
    (check : ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) :
    ∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e := by
  intro a b x u w y v z ea eb xu ue xw yv wz
  rcases cases u with blank|⟨j,uj⟩
  · exact (inward_blank ue blank e ee).elim
  rcases cases x with blank|⟨i,xi⟩
  · exact (inward_blank xu blank j uj).elim
  obtain ⟨k,ak⟩ := weave_active xi xu
  obtain ⟨s,ws⟩ := single_live xw xi
  have live : ∃ t, Q y t := by
    rcases wz.2 with ⟨blank,_⟩|⟨_,_,⟨_,t,_,yt,_⟩,_⟩
    · exact (blank s ws).elim
    exact ⟨t,yt⟩
  obtain ⟨t,yt⟩ := live
  have actual := normalize_rebase sym (weave_id cover yt) (keep a k ea ak) yv
  exact check _ _ _ _ _ _ ea eb xu ue xw ((actual w z).mp wz)

end

/-! ## RHWeaveUnit -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e a b i j k r s t u v w x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Taking the intermediate pair to be the anchor recovers the
    former exchange rule, even before testing whether e is live. -/
theorem weave_old (via : ∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) :
    ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e :=
  fun a b x u w z ea eb xu ue xw wz =>
    via a b x u w e a z ((ea.1 e).mp (.inl am_refl)) ((eb.1 e).mp (.inl am_refl))
      xu ue xw ea wz

/-- The specialization of exchange at the unit tests only one
    column after a return through an arbitrary intermediate pair. -/
theorem weave_loop (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (ee : Q e e)
    (via : ∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e)
    (ea : Contact.A Q e a) (ai : Q a i)
    (eb : Contact.A Q e b) (bj : Q b j) (back : ContactPath Q e b a e)
    (xu : ContactPath Q e a x u) (bz : ContactPath Q x u b z) :
    Q z e :=
  via a b e a b x u z ea eb (weave_mark flat reg ee ai ea) back
    (weave_mark flat reg ee bj eb) xu bz

/-- Transport the second proposed output on the first route back
    to the axis. Both endpoints hit e, hence they have the same
    row. Reading the comparison backwards gives equality at x. -/
theorem weave_live (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (via : ∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e)
    (ea : Contact.A Q e a) (ai : Q a i) (xt : Q x t)
    (xu : ContactPath Q e a x u) (xv : ContactPath Q e a x v) :
    Contact.Row Q u v := by
  obtain ⟨b,j,eb,bj,back⟩ := weave_to_unit flat cover ee ea ai
  obtain ⟨s,us⟩ := single_live xu xt
  obtain ⟨k,vk⟩ := single_live xv xt
  obtain ⟨z,bz⟩ := cover _ _ _ _ xt us ((xu.1 x).mp (.inl am_refl)) b
  obtain ⟨r,_,_,br,zr⟩ := weave_route sym flat reg ((xv.1 x).mp (.inl am_refl)) vk bj bz
  have ze := weave_loop flat reg ee via ea ai eb bj back xu bz
  have re := weave_loop flat reg ee via ea ai eb bj back xv br
  have same := ge_touch (frame_direction.mp ((zr.1 z).mp (.inl am_refl))) ze re
  have uv := (xv.1 u).mp ((xu.1 u).mpr (.inl am_refl))
  have rev := weave_reverse flat us vk uv ze zr
  exact incidence_unique sym (repeat_paired.mpr (sc_refl Q)) rfl rfl (echo_name (am_rev same) rev)

theorem weave_unique (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (via : ∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) :
    ∀ a i, Contact.A Q e a → Q a i → ∀ x u v, ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v := by
  intro a i ea ai x u v xu xv
  rcases cases x with blank|⟨t,xt⟩
  · exact fun j => ⟨fun h => (inward_blank xu blank j h).elim,fun h => (inward_blank xv blank j h).elim⟩
  exact weave_live sym flat reg cover ee via ea ai xt xu xv

end

/-! ## RHWeaveOrder -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k l m r s t u v w x y z : X}
variable {h : X}
variable {A B H G : X → X → Prop}

/-- A single hit on the exchanged route pins the two composite
    actions at every input. No normalizing or root law enters. -/
theorem weave_commute (sym : ∀ x y, Q x y → Q y x)
    (total : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e)
    (check : ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) : hs_pair_order Q := by
  intro H G A B y i j l m pair other yi ij yl lm
  obtain ⟨a,ea⟩ := pair.1.1 e
  obtain ⟨b,eb⟩ := other.1.1 e
  obtain ⟨u,ue⟩ := other.1.2.1 e
  obtain ⟨x,xu⟩ := pair.1.2.1 u
  obtain ⟨w,xw⟩ := other.1.1 x
  obtain ⟨z,wz⟩ := pair.1.1 w
  have cover := weave_id total ee
  have left := repeat_paired.mpr pair
  have right := repeat_paired.mpr other
  have ze := check a b x u w z (incidence_lift left ea ea (cover e))
    (incidence_lift right eb eb (cover e)) (incidence_lift left ea xu (cover x))
    (incidence_lift right eb ue (cover u)) (incidence_lift right eb xw (cover x))
    (incidence_lift left ea wz (cover w))
  have fwd := repeat_paired.mpr (sc_join pair other)
  have rev := repeat_paired.mpr (sc_join other pair)
  have xe : (∃ v, H x v ∧ A v e) := ⟨u,xu,ue⟩
  have xz : (∃ v, A x v ∧ H v z) := ⟨w,xw,wz⟩
  have ez := (rev.1.2.2 xz e).mp ((fwd.1.2.2 xe e).mpr (.inl am_refl))
  have row := ge_touch (frame_direction.mp ez) ee ze
  obtain ⟨t,te⟩ := fwd.2.1.2.1 e
  have xt := (fwd.2.2 xe te).mpr ee
  have route := incidence_lift rev xz ⟨l,yl,lm⟩ (weave_id total xt y)
  exact incidence_unique sym fwd xe ⟨i,yi,ij⟩ (echo_name (am_rev row) route)

/-- What old exchange alone already supplies. The first statement
    applies only to actual paired comparisons. The second statement
    concerns point paths on the unit direction. -/
theorem weave_prior (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    hs_pair_order Q ∧ (∀ a i x t u v, Contact.A Q e a → Q a i → Contact.A Q e x → Q x t →
      ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v) := by
  obtain ⟨ee,_,_,_,_,cover⟩ := pivot_recover h
  obtain ⟨_,sym,point,resolve,carry,check,_⟩ := h
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have short := weave_shorten flat reg (reach_cases point resolve) ee check
  exact ⟨weave_commute sym cover ee check,weave_axis sym flat reg cover ee short⟩

/-- The strengthened exchange has an exact cost. In the other
    tests it is equivalent to old exchange plus row uniqueness for
    unit-based paths. Neither side asks for a square root. -/
theorem weave_difference (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ↔ (∀ a i, Contact.A Q e a → Q a i → ∀ x u v, ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v) := by
  obtain ⟨ee,_,_,_,_,cover⟩ := pivot_recover h
  obtain ⟨_,sym,point,resolve,carry,check,_⟩ := h
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have cases := reach_cases point resolve
  exact ⟨weave_unique sym flat reg cases cover ee,
    fun unique => weave_insert sym cases cover ee (weave_keep sym resolve carry cover ee unique)
      (weave_shorten flat reg cases ee check)⟩

/-- Recover global pairs and commutation before any middle point,
    selected table, shift or perpendicular output is used. -/
theorem weave_recover (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    Q e e ∧ hs_pair_order Q ∧ (∀ k a t i, Q k t → Q a i → Contact.A Q k a →
    ∀ x u v, ContactPath Q k a x u → ContactPath Q k a x v → Contact.Row Q u v) ∧
    ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b) := by
  obtain ⟨split,sym,point,resolve,carry,via,eq,law⟩ := h
  have old := And.intro split (And.intro sym (And.intro point (And.intro resolve
    (And.intro carry (And.intro (weave_old via) (And.intro eq law))))))
  obtain ⟨ee,_,_,_,_,cover⟩ := pivot_recover old
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have unique := (weave_difference old).mp via
  have short := weave_shorten flat reg (reach_cases point resolve) ee (weave_old via)
  exact ⟨ee,(weave_prior old).1,weave_all sym resolve carry cover ee unique,
    weave_pairs sym flat reg cover ee short (weave_keep sym resolve carry cover ee unique)⟩

end

/-! ## RHWeaveAlgebra -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k l p r s t u v w x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- The bare middle point is exactly surjectivity of the square map
    on the unit direction. No square-root function is chosen. -/
theorem weave_roots (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a) ↔ (∀ y, Contact.A Q e y → ∃ a, PathMul Q e a a y) := by
  have ee := (weave_recover h).1
  obtain ⟨split,sym,point,resolve,carry,via,eq,law⟩ := h
  obtain ⟨_,_,_,_,_,cover⟩ := pivot_recover (Q := Q) (e := e)
    ⟨split,sym,point,resolve,carry,weave_old via,eq,law⟩
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have cases := reach_cases point resolve
  have id := weave_id cover ee
  constructor
  · intro step y ey
    rcases cases y with z|⟨s,ys⟩
    · exact ⟨y,.inl ⟨z,z⟩⟩
    rcases ey with row|off
    · exact ⟨e,.inr ⟨id e,inward_name (id e) (am_rev row)⟩⟩
    obtain ⟨a,ya⟩ := step y s ys off
    have ea := (ya.1 e).mp (.inr off)
    obtain ⟨i,ai⟩ := single_live ya ys
    exact ⟨a,.inr ⟨weave_mark flat reg ee ai ea,weave_transpose ya⟩⟩
  intro root y s ys off
  obtain ⟨a,p⟩ := root y (.inr off)
  rcases p with ⟨_,zy⟩|⟨_,ay⟩
  · exact (zy s ys).elim
  exact ⟨a,weave_transpose ay⟩

end

/-! ## RHWeaveInputs -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k l p r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A : X → X → Prop}

/-- Recover the earlier unit step, including the forgotten output law. -/
theorem weave_supply (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨split,sym,point,resolve,carry,step,via,eq,law⟩ := h
  obtain ⟨ee,_,all,_⟩ := weave_recover (Q:=Q) (e:=e)
    ⟨split,sym,point,resolve,carry,via,eq,law⟩
  refine ⟨split,sym,point,resolve,carry,?_,weave_old via,eq,law⟩
  intro y s ys off
  obtain ⟨a,ya⟩ := step y s ys off
  have ea := (ya.1 e).mp (.inr off)
  obtain ⟨i,ai⟩ := single_live ya ys
  exact ⟨a,ya,all a e i e ai ee (local_incidence ea)⟩

/-- Conversely the full earlier conjunction supplies the exchange
    through an intermediate pair. This direction uses the unit step. -/
theorem weave_back (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨_,ee,p,_⟩ := pivot_inputs h
  obtain ⟨split,sym,point,resolve,carry,step,check,eq,law⟩ := h
  have old := And.intro split (And.intro sym (And.intro point (And.intro resolve
    (And.intro carry (And.intro check (And.intro eq law))))))
  obtain ⟨_,_,_,_,_,cover⟩ := pivot_recover old
  refine ⟨split,sym,point,resolve,carry,?_,(weave_difference old).mpr ?_,eq,law⟩
  · intro y s ys off
    obtain ⟨a,ya,_⟩ := step y s ys off
    exact ⟨a,ya⟩
  intro a i ea ai x u v xu xv
  rcases incidence_reach (normalize_axis sym p ee) ea with z|⟨_,_,pair,hit⟩
  · exact (z i ai).elim
  obtain ⟨b,eb⟩ := pair.2.1.1 e
  have path := incidence_pair sym (weave_id cover ee) pair hit eb
  exact incidence_unique sym path (weave_mark (pivot_flat sym carry) (pivot_transfer carry)
    ee ai ea) xu xv

theorem weave_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) :=
  weave_back (pivot_necessary s)

end

/-! ## RHRereadInputs -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k l p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A : X → X → Prop}

/-- All nine point tests of the previous criterion follow. -/
theorem reread_supply (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨cells,fixed,quiet,pin,split,eq,law⟩ := h
  obtain ⟨sym,ee,point,resolve,carry,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  obtain ⟨cover,roots,pairs⟩ := reread_paths (Q:=Q) (e:=e) ⟨cells,fixed,quiet,split,eq,law⟩
  have comm : hs_pair_order Q := (reread_transpose cells).mp pin
  have old := And.intro split (And.intro sym (And.intro point (And.intro resolve
    (And.intro carry (And.intro (reread_exchange ee comm pairs) (And.intro eq law))))))
  have via := (weave_difference old).mpr (by
    intro a i ea ai x u v xu xv
    obtain ⟨_,p⟩ := pairs e a e i ee ai ea
    exact incidence_unique sym p (weave_mark (pivot_flat sym carry) (pivot_transfer carry)
      ee ai ea) xu xv)
  have step := (weave_roots (Q:=Q) (e:=e) ⟨split,sym,point,resolve,carry,via,eq,law⟩).mpr roots
  exact ⟨split,sym,point,resolve,carry,step,via,eq,law⟩

/-- Recover the hypotheses on the same table from a normalized solution. -/
theorem reread_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  have cells := (recovery_tests.mp s).1
  obtain ⟨split,sym,point,resolve,carry,_,via,eq,law⟩ := weave_necessary s
  have quiet := reread_reciprocal sym (pivot_transfer carry)
  have old := And.intro split (And.intro sym (And.intro point (And.intro resolve
    (And.intro carry (And.intro (weave_old via) (And.intro eq law))))))
  have comm : hs_pair_order Q := (weave_prior old).1
  exact ⟨cells,cancel_fixed point,fun k x i _ => quiet k x i,(reread_transpose cells).mpr comm,
    split,eq,law⟩

end

/-! ## RHFinishInputs -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A H G : X → X → Prop}

/-- Normalize live directions before testing order at the unit.
    The square sends x to a, then a to the contact v of k. -/
theorem finish_normal (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) :
    Normalizes Q := by
  obtain ⟨cells,fixed,quiet,split,eq,test⟩ := h
  have law := (finish_translation (Q:=Q) (e:=e) ⟨cells,fixed,quiet,split,eq⟩).mp test
  obtain ⟨cover,_⟩ := reread_paths (Q:=Q) (e:=e) ⟨cells,fixed,quiet,split,eq,law⟩
  obtain ⟨sym,_,_,resolve,carry,_,_,axis⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  rintro k x kx ⟨t,kt⟩ ⟨s,xs⟩
  obtain ⟨v,kv,hit⟩ := report_internal fixed resolve kt
  have xv := (pivot_flat sym carry k x t s kt xs kx v).mp kv
  obtain ⟨H,G,a,p,xa,av⟩ := ((axis x s v xs).mp xv).resolve_left (fun z => z k (sym _ _ hit))
  obtain ⟨j,sj⟩ := p.2.1.1 s
  have id := weave_id cover ((p.2.2 xa sj).mp xs)
  obtain ⟨b,ab⟩ := p.2.1.1 a
  have pair := incidence_pair sym id p av ab
  refine ⟨a,v,(p.1.2.2 av a).mp (.inl am_refl),hit,⟨pair.1.1,?_⟩,
    incidence_lift p av xa (id x)⟩
  intro u w l y z ul wl uy wz
  obtain ⟨m,lm⟩ := pair.2.1.1 l
  exact ⟨m,fun i => (pair.2.1.2.2 lm i).mp,(pair.2.2 uy lm).mp ul,(pair.2.2 wz lm).mp wl⟩

/-- Supply all seven tests to the previous theorem. -/
theorem finish_supply (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨cells,fixed,quiet,pin,split,eq,test⟩ := h
  exact ⟨cells,fixed,quiet,pin,split,eq,
    (finish_translation (Q:=Q) (e:=e) ⟨cells,fixed,quiet,split,eq⟩).mp test⟩

/-- Use the order at the unit to construct the normalized second
    reference, the perpendicular outputs and the agreement law. -/
theorem finish_frame (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) :
    ∃ f, Q f f ∧ (∀ t, Contact.A Q e t → ¬ Q f t) ∧
    (∀ x, ∃ v, PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  have live := sample_supply (report_supply (reach_supply
    (pivot_supply (weave_supply (reread_supply (finish_supply h))))))
  obtain ⟨x,y,xy,miss⟩ := live.2.1
  obtain ⟨r,ee,probe,join,cycle,f,o,d,c,ff,zero,fe,both,de,df,ce,dc,unit,assoc⟩ :=
    (corner_cases (silence_supply (live_supply live))).resolve_left (fun bad => miss (bad.1 x y xy))
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have quiet (t : X) (et : Contact.A Q e t) (ft : Q f t) :=
    echo_quiet sym norm ee fe et (.inl am_refl) (sym _ _ ft)
  have test := diag_tests r zero ee ff fe probe join both de df unit assoc
  have eq := diag_reflect r zero ee ff fe probe join both de df test ce dc
  obtain ⟨n,en,no⟩ := diag_predecessor r zero ee ff fe probe de df ce dc
  have slide := diag_slide r zero ee fe eq en no
  have order : hs_pair_order Q := (diag_products r ee).mpr cycle
  exact ⟨f,ff,quiet,diag_turn r zero ee ff fe probe join eq slide order de df ce dc,
    diag_agreement r zero ee ff fe probe join both de df test⟩

/-- The independent construction of displacements applies to
    the very reference used for the turn and agreement. -/
theorem finish_inputs (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨f,ff,perp,turn,keep⟩ := finish_frame h
  obtain ⟨cells,fixed,quiet,_,split,eq,test⟩ := h
  have first := And.intro cells (And.intro fixed (And.intro quiet (And.intro split (And.intro eq test))))
  have step := ((finish_step first).2.2 f f perp ff).2.2.2
  obtain ⟨sym,ee,_⟩ := self_return_iff.mp cells
  refine ⟨sym,ee,finish_normal first,f,ff,?_,keep⟩
  intro x
  obtain ⟨u,xu⟩ := step x
  obtain ⟨v,xv⟩ := turn x
  exact ⟨u,v,xu,xv⟩

theorem finish_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q := by
  obtain ⟨cells,fixed,quiet,pin,split,eq,law⟩ := reread_necessary s
  exact ⟨cells,fixed,quiet,pin,split,eq,
    (finish_translation (Q:=Q) (e:=e) ⟨cells,fixed,quiet,split,eq⟩).mpr law⟩

end

/-! ## RHTableRectangle -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b d i j k l m n p q s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A R T H G : X → X → Prop}

/-- Necessity only. In a solution the two opposite edges are realized by
    the same slide. At either end the two readings determine the output row. -/
theorem table_rectangle (sol : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y) := by
  obtain ⟨cells,fixed,quiet,_⟩ := finish_necessary sol
  obtain ⟨sym,ee,_,resolve,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  have whole := (self_return_iff.mp cells).2.2
  have norm := (normalize_criterion.mp sol).2.2.1
  obtain ⟨_,_,_,s⟩ := sol
  obtain ⟨_,_,run,_,R,_,f,_,tr,fe,ej,jj,off,both,⟨_,_,m,fy,ye⟩,_⟩ := contact_directions s ee
  obtain ⟨rot,o,T,zero,slide,oe,cover⟩ := early_prepare sym ee whole tr fe ej jj off both m fy ye
  have ff := (rot.1.edge fe fe).mpr ee
  have probe (k x : X) : (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t := by
    rcases resolve k x with h|⟨_,z,h⟩
    · exact .inl h
    exact .inr (fun i ki xi => z i ((h i ki).mp xi))
  have unlit (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    off f e fe b (local_incidence fb) (sym _ _ eb)
  have perp := silence_perp (echo_contact.mp ⟨sym,norm⟩) zero ee ff unlit probe both
  intro l i li miss d k t p a q x y de ke tp aq xy ta pq dt da
  have line := echo_line sym norm ff ((perp l).2.mpr miss) li
  have convertLine {u v : X} (h : Contact.Agree Q l u v) : Contact.Agree Q f u v :=
    fun b fb => h b ((line b).mp fb)
  obtain ⟨M,n,h⟩ := table_move sym ee whole zero slide oe both (convertLine tp)
  obtain ⟨w,aw⟩ := n.toParallel.total a
  have pw := table_agree sym n ee h aw ta
  have af := (frame_directional sym).mpr (n.along aw)
  have wq := both w q (fun b eb => (pw b eb).symm.trans (pq b eb))
    (fun b fb => (af b fb).symm.trans (convertLine aq b fb))
  obtain ⟨z,xz⟩ := n.toParallel.total x
  have tag := finish_tag cells quiet
  have axis := local_polar sym ee whole rot fe both
  have left := table_carry sym ee whole tag axis n de ee h xz dt
  have right := table_carry sym ee whole tag axis (axis_slide_sat n) de ke
    (show ∃ j, M a j ∧ SameRow Q j q from ⟨w,aw,wq⟩)
    (show ∃ j, M x j ∧ SameRow Q j z from ⟨z,xz,am_refl⟩) da
  have xf := (frame_directional sym).mpr (n.along xz)
  have zf : Contact.Agree Q f z y :=
    fun b fb => (xf b fb).symm.trans (convertLine xy b fb)
  have update {u b : X} (be : Q b e) (old : Contact.Match Q d u b z)
      (new : Contact.Match Q d u b y) : Contact.Row Q z y := by
    have eq := (reread_agree sym (reread_orbit cells quiet) b e z y be).mp
      (raw_chain (raw_flip old) new)
    exact early_separate_f sym ee zero rot fe run cover slide oe be
      ((frame_directional sym).mp zf) ((frame_directional sym).mp eq)
  have rename {u b : X} (old : Contact.Match Q d u b z) (row : Contact.Row Q z y) :
      Contact.Match Q d u b y :=
    fun H G pair i j di bj => (old H G pair i j di bj).trans
      ⟨fun jz => sym _ _ ((row j).mp (sym _ _ jz)),fun jy => sym _ _ ((row j).mpr (sym _ _ jy))⟩
  exact ⟨fun h => rename right (update ee left h),fun h => rename left (update ke right h)⟩

theorem table_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y) := by
  obtain ⟨cells,fixed,quiet,order,split,eq,_⟩ := finish_necessary s
  obtain ⟨sym,_,_,resolve,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  obtain ⟨o,z⟩ := single_blank split resolve eq
  refine ⟨table_return.mpr ⟨cells,fixed,quiet,order⟩,?_,table_rectangle s⟩
  intro x y
  obtain ⟨k,i,ki,g⟩ := eq x y
  exact ⟨k,i,o,ki,fun ko => z k (sym _ _ ko),g⟩

end

/-! ## RHTableSplit -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k p q s t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- Construct the missing live diagonal. Either the perpendicular
    reference itself misses, or a joint point with e does. -/
theorem table_missing (h : ((∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y)) :
    ∃ x y, Q x y ∧ ¬ Q x x := by
  obtain ⟨first,common,rect⟩ := h
  obtain ⟨sym,ee,_,resolve,carry,_⟩ := reread_recover first
  obtain ⟨o,zero⟩ := table_blank first common
  have eq := table_common common
  obtain ⟨f,s,fs,same⟩ := eq e o
  rcases reach_contact sym resolve f f with ff|miss
  · have flat := pivot_flat sym carry
    have reg := pivot_transfer carry
    have fe (t : X) (ft : Contact.A Q f t) (et : Q e t) := zero t ((same t ft).mp et)
    have quiet (t : X) (et : Contact.A Q e t) (ft : Q f t) :=
      reach_quiet sym flat reg ee fe et (.inl am_refl) (sym _ _ ft)
    have visible := table_visible sym flat reg (fun _ _ => report_internal first.2.1 resolve)
      ee zero rect fs quiet
    obtain ⟨d,ed,fd⟩ := finish_joint sym flat reg resolve eq ee fs visible
      (.inl am_refl) (.inl am_refl) ee fs
    have de := sym _ _ ed
    have df := sym _ _ fd
    exact ⟨d,e,de,table_diagonal sym ee (self_return_iff.mp first.1).2.2 zero rect quiet fe ff de df⟩
  exact ⟨f,s,fs,miss⟩

theorem table_split (h : ((∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y)) :
    ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t := by
  obtain ⟨sym,_,point,resolve,_⟩ := reread_recover h.1
  exact single_split sym point resolve (table_missing h)

/-- The old comparison is the rectangle with one edge silent on e
    and the opposite edge contacting e. -/
theorem table_composition (first : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t))
    (rect : ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y)) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q := by
  obtain ⟨sym,ee,_,_,carry,_⟩ := reread_recover first
  intro f d quiet de df k x y p q t s ke pe qe ft fs xy pt qs dt dp ds
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have ts : Contact.Agree Q e t s := fun j ej =>
    ⟨fun tj => (reach_quiet sym flat reg (sym _ _ df) quiet ft ej tj).elim,
     fun sj => (reach_quiet sym flat reg (sym _ _ df) quiet fs ej sj).elim⟩
  have pq := reach_read sym flat ee (.inl am_refl) pe qe
  exact raw_flip ((rect f d (sym _ _ df) quiet d k t p s q x y de ke
    (fun j fj => (pt j fj).symm) (fun j fj => (qs j fj).symm) xy ts pq dt ds).mp dp)

/-- Construct the seven earlier tests, including nontriviality,
    before introducing any displacement or frame. -/
theorem table_supply (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y)) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q := by
  obtain ⟨back,common,rect⟩ := h
  obtain ⟨cells,fixed,quiet,pin⟩ := table_recover back
  have first := And.intro cells (And.intro fixed quiet)
  exact ⟨cells,fixed,quiet,pin,table_split ⟨first,common,rect⟩,
    table_common common,table_composition first rect⟩

theorem table_inputs (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  finish_inputs (table_supply h)

end

/-! ## RHTransitRectangle -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a b d i j k l m p q s t u v x y : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- Apply the single contact test to preimages of all six inputs.
    No commutation or slide law is needed for this step. -/
theorem transit_all (back : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a))
    (unit : ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) :
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d l k t p s q x y, Q d e → Q l e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t l x → Contact.Match Q d s k x →
      Contact.Match Q d p l y → Contact.Match Q d q k y := by
  have sym := (self_return_iff.mp (table_cells back)).1
  intro f i fi off d l k t p s q x y de le ke tp sq xy ts pq dt ds dp H G pair j m dj km
  obtain ⟨t',rt⟩ := pair.2.1.2.1 t
  obtain ⟨p',rp⟩ := pair.2.1.2.1 p
  obtain ⟨s',rs⟩ := pair.2.1.2.1 s
  obtain ⟨q',rq⟩ := pair.2.1.2.1 q
  obtain ⟨x',rx⟩ := pair.2.1.2.1 x
  obtain ⟨y',ry⟩ := pair.2.1.2.1 y
  have a := repeat_paired.mp pair
  have bit := transit_bit back unit f i fi off d l k t' p' s' q' x' y' de le ke
    (transit_pull sym pair rt rp tp) (transit_pull sym pair rs rq sq)
    (transit_pull sym pair rx ry xy) (transit_pull sym pair rt rs ts)
    (transit_pull sym pair rp rq pq) (raw_second dt a rt rx)
    (raw_second ds a rs rx) (raw_second dp a rp ry)
  exact (pair.2.2 dj rq).symm.trans (bit.trans (pair.2.2 km ry))

theorem transit_rectangle (back : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a))
    (unit : ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) :
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y) := by
  have ee := (self_return_iff.mp (table_cells back)).2.1
  intro f i fi off d k t p s q x y de ke tp sq xy ts pq dt ds
  have both := transit_all back unit f i fi off d
  exact ⟨both e k t p s q x y de ee ke tp sq xy ts pq dt ds,
    both k e s q t p x y de ke ee sq tp xy (fun _ h => (ts _ h).symm)
      (fun _ h => (pq _ h).symm) ds dt⟩

theorem transit_supply (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) :
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y) :=
  ⟨h.1,h.2.1,transit_rectangle h.1 h.2.2⟩

/-- Both outputs are obtained at the same reference. -/
theorem transit_inputs (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  table_inputs (transit_supply h)

end

/-! ## RHRecenterInputs -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i j k t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

theorem recenter_negative (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      ProjectionLink Q e a e a b → Q e b := by
  intro a b _ _ link
  have eq := recenter_cancel ret (recenter_local ee link)
  exact sym _ _ ((eq e).mp ee)

theorem recenter_unit :
    ((∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) ↔
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      ProjectionLink Q e a e a b → Q e b :=
  ⟨fun h => ⟨h.1,h.2.1,fun a b ea eb => (h.2.2 a b ea eb).mpr⟩,
   fun h => ⟨h.1,h.2.1,fun a b ea eb =>
    ⟨recenter_positive h.1 h.2.1 ea eb,h.2.2 a b ea eb⟩⟩⟩

theorem recenter_supply (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b) := by
  obtain ⟨sym,ee,_⟩ := self_return_iff.mp (table_cells h.1)
  exact recenter_unit.mpr ⟨h.1,recenter_common h,recenter_negative sym ee h.2⟩

/-- Neither an arithmetic operation nor an assumed frame occurs
    on the path to these outputs. -/
theorem recenter_inputs (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  transit_inputs (recenter_supply h)

end

/-! ## RHTransitValue -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A R T : X → X → Prop}

/-- The invariant predicates include the saturated graph of each
    recovered slide. The reference f is internal to this proof. -/
theorem transit_follow (sym : ∀ x y, Q x y → Q y x)
    (sep : ∀ k, Q k e → Generation.Separates Q f k)
    (axis : ∀ a, Contact.Agree Q f a e ↔ Contact.A Q e a)
    (same : ∀ l i, Q l i → (∀ t, Contact.A Q e t → ¬ Q l t) →
      ∀ j, Contact.A Q f j ↔ Contact.A Q l j)
    (m : Slide Q f M) (xy : M x y) (link : ProjectionLink Q e x y u v) :
    ∃ w, M u w ∧ SameRow Q w v := by
  apply (link (fun p q => ∃ w, M p w ∧ SameRow Q w q) ?_).mp ⟨y,xy,am_refl⟩
  intro l i li miss k r s a b ke rs
  exact transit_keep sym sep axis m ke (fun j fj => rs j ((same l i li miss j).mp fj))

/-- The unit comparison and the full addition graph on arbitrary
    inputs are recovered together. The blank can have several names. -/
theorem transit_value (sol : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) ∧
    ∀ o a x y, Origin Q o → Contact.A Q e a →
      (ProjectionLink Q e o a x y ↔ IntrinsicSum Q a x y) := by
  obtain ⟨cells,fixed,quiet,_⟩ := finish_necessary sol
  obtain ⟨sym,ee,_,resolve,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  have whole := (self_return_iff.mp cells).2.2
  have norm := (normalize_criterion.mp sol).2.2.1
  obtain ⟨_,_,_,s⟩ := sol
  have dirs := contact_directions s ee
  obtain ⟨_,_,run,_,R,_,f,_,tr,fe,ej,jj,off,both,⟨_,d,m,fd,de⟩,_⟩ := contact_directions s ee
  obtain ⟨rot,o,T,zero,slide,oe,cover⟩ := early_prepare sym ee whole tr fe ej jj off both m fd de
  have ff := (rot.1.edge fe fe).mpr ee
  have df := (m.2.2 fd f (.inl rfl)).mp ff
  have probe (k x : X) : (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t := by
    rcases resolve k x with h|⟨_,z,h⟩
    · exact .inl h
    exact .inr (fun i ki xi => z i ((h i ki).mp xi))
  have unlit (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    off f e fe b (local_incidence fb) (sym _ _ eb)
  have perp := silence_perp (echo_contact.mp ⟨sym,norm⟩) zero ee ff unlit probe both
  have line (l i : X) (li : Q l i) (miss : ∀ t, Contact.A Q e t → ¬ Q l t) :=
    echo_line sym norm ff ((perp l).2.mpr miss) li
  have sep (k : X) (ke : Q k e) : Generation.Separates Q f k :=
    early_separate_f sym ee zero rot fe run cover slide oe ke
  have axis := local_polar sym ee whole rot fe both
  constructor
  · intro a b ea eb
    have ae := (axis a).mpr ea
    constructor
    · intro hit
      have eq := ge_touch (frame_direction.mp eb) ee (sym _ _ hit)
      exact transit_edge ff (fun i ei => hs_perp_line rot fe (frame_direction.mp ei))
        ee ae ea eb (fun _ _ => Iff.rfl) (fun i _ => eq i)
    intro link
    obtain ⟨M,n,move⟩ := table_move sym ee whole zero slide oe both ae
    obtain ⟨v,av,vb⟩ := transit_follow sym sep axis line n move link
    have row := am_trans (pmx_row sym (pmx_of n.toParallel) move av am_refl) vb
    exact sym _ _ ((row e).mp ee)
  intro z a x y blank ea
  constructor
  · intro link
    obtain ⟨_,M,n,za,_⟩ := axis_sum_total sym ee zero run slide oe (frame_direction.mp ea) o
    have row : SameRow Q o z := fun i => ⟨fun h => (zero i h).elim,fun h => (blank i h).elim⟩
    obtain ⟨b,zb⟩ := n.toParallel.total z
    have ba := pmx_row sym (pmx_of n.toParallel) zb za (am_rev row)
    have sat := axis_slide_sat n
    have start : ∃ i, M z i ∧ SameRow Q i a := ⟨b,zb,ba⟩
    obtain ⟨w,zw,wy⟩ := transit_follow sym sep axis line sat start link
    exact ((axis_sum_iff dirs blank rot fe).mp
      (show AxisSum Q f z a x y from
        ⟨_,axis_slide_sat sat,⟨a,start,am_refl⟩,w,zw,wy⟩)).2
  intro add
  obtain ⟨_,n,za,xy⟩ := (axis_sum_iff dirs blank rot fe).mpr ⟨frame_direction.mp ea,add⟩
  exact transit_three sym ee whole blank rot fe de df axis n za xy

end

/-! ## RHRecenterDifference -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i k r s t u v w x y : X}
variable {K L : X → X → X → Prop} {g : X}
variable {A U V : X → X → Prop}

/-- A single joint projection keeps the additive increment. Its
    projected pair lies on one axis, so subtraction there suffices. -/
theorem recenter_project (s : rax_solution Q e K L) (ee : Q e e)
    (kk : Q k k) (ka : Contact.A Q k a) (kb : Contact.A Q k b)
    (link : ProjectionLink Q k x y a b) (c : X) :
    IntrinsicSum Q c x y ↔ IntrinsicSum Q c a b := by
  obtain ⟨U,V,other⟩ := (act_loop s ee).mpr kk
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp other)
  have g := an_group w
  obtain ⟨d,ad⟩ := g.reversible.onto a b
  have kd := frame_direction.mpr (az_diff_axis w (frame_direction.mp ka) (frame_direction.mp kb) ad)
  have add := (transit_value (Q:=Q) (e:=k) ⟨kk,U,V,other⟩).2
  have start := (add o d a b g.origin kd).mpr (an_swap w ad)
  have dx := (add o d x y g.origin kd).mp (transit_join start (transit_rev link))
  constructor
  · intro cx
    have dc := g.cancel (an_swap w dx) (an_swap w cx) am_refl
    exact (ag_rows w dc am_refl am_refl).mp (an_swap w ad)
  intro ca
  have dc := g.cancel ad (an_swap w ca) am_refl
  exact (ag_rows w dc am_refl am_refl).mp dx

theorem recenter_measure (s : rax_solution Q e K L) (ee : Q e e)
    (link : PairLink Q x y u v) (c : X) :
    IntrinsicSum Q c x y ↔ IntrinsicSum Q c u v := by
  apply link (IntrinsicSum Q c)
  intro k kk f i fi off d r t a b dk rt ka kb ra tb
  exact recenter_project s ee kk ka kb (transit_edge fi off dk rt ka kb ra tb) c

/-- Every increment lies on some normalized axis. The witness
    disappears on passing to the relation on pairs. -/
theorem recenter_axis (s : rax_solution Q e K L) (ee : Q e e) (a : X) :
    ∃ k, Q k k ∧ Contact.A Q k a := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨b,V,d,ab,eb⟩ := rs_turns w (ra_origin w) a
  obtain ⟨k,ke⟩ := d.right e
  exact ⟨k,(d.edge ke ke).mpr ee,frame_direction.mpr ((ir_aligned d ke ab).mpr eb)⟩

/-- The graph of addition on the whole space. Both summands
    may be off the originally marked direction. -/
theorem recenter_sum (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ o a x y, Origin Q o → (PairLink Q o a x y ↔ IntrinsicSum Q a x y) := by
  intro o a x y zero
  constructor
  · intro link
    obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
    exact (recenter_measure s ee link a).mp ((an_group w).reversible.toProbeSum.zero zero a).2
  intro add
  obtain ⟨k,kk,ka⟩ := recenter_axis s ee a
  have read := (transit_value (Q:=Q) (e:=k) ⟨kk,(act_loop s ee).mpr kk⟩).2
  exact recenter_local kk ((read o a x y zero ka).mpr add)

/-- Being linked through arbitrary changes of reference has
    exactly the force of having the same difference. -/
theorem recenter_difference (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ x y u v, PairLink Q x y u v ↔ ∃ a, IntrinsicSum Q a x y ∧ IntrinsicSum Q a u v := by
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have g := an_group w
  intro x y u v
  constructor
  · intro link
    obtain ⟨a,xa⟩ := g.reversible.onto x y
    exact ⟨a,an_swap w xa,(recenter_measure s ee link a).mp (an_swap w xa)⟩
  rintro ⟨a,ax,au⟩
  exact recenter_join (recenter_rev ((recenter_sum s ee o a x y g.origin).mpr ax))
    ((recenter_sum s ee o a u v g.origin).mpr au)

end

/-! ## RHRecenterReturn -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a d i j k s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A H G : X → X → Prop}

theorem recenter_row (s : rax_solution Q e K L) (ee : Q e e) :
    PairLink Q t x t k ↔ Contact.Row Q x k := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  constructor
  · intro h
    obtain ⟨_,tx,tk⟩ := (recenter_difference s ee _ _ _ _).mp h
    exact (an_group w).single tx tk
  intro row
  obtain ⟨a,ax⟩ := (an_group w).reversible.onto t x
  exact (recenter_difference s ee _ _ _ _).mpr
    ⟨a,an_swap w ax,an_swap w ((ag_rows w am_refl am_refl row).mp ax)⟩

/-- Replay can also prescribe an arbitrary endpoint, even a blank. -/
theorem recenter_end (s : rax_solution Q e K L) (ee : Q e e)
    (o x y : X) : ∃ a, PairLink Q x y a o := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have g := an_group w
  obtain ⟨d,xd⟩ := g.reversible.onto x y
  obtain ⟨a,da⟩ := g.reversible.onto d o
  exact ⟨a,(recenter_difference s ee x y a o).mpr ⟨d,an_swap w xd,da⟩⟩

theorem recenter_return (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  apply recenter_split.mpr
  refine ⟨?_,fun _ _ _ => (recenter_row s ee).mp⟩
  intro x y _ _
  obtain ⟨a,link⟩ := recenter_end s ee o x y
  exact ⟨o,a,ra_origin w,link⟩

theorem recenter_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine ⟨?_,fun h => normalize_criterion.mpr (recenter_inputs h)⟩
  rintro ⟨ee,K,L,s⟩
  exact ⟨(table_necessary ⟨ee,K,L,s⟩).1,recenter_return s ee⟩

end

/-! ## RHRecenterUnmarked -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a i j k p q s t u v x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A U V H G : X → X → Prop}

/-- A single contact and the contact return law force the existence
    of a diagonal contact. No preferred mark is supplied. -/
theorem recenter_mark (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t)
    (hit : Q x y) : ∃ e, Q e e := by
  obtain ⟨o,a,blank,link⟩ := (recenter_split.mp ret).1 x x y hit
  have h := (link (fun _ s => Origin Q s ∨ ∃ e, Q e e)
    (fun e ee _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun _ => .inr ⟨e,ee⟩,fun _ => .inr ⟨e,ee⟩⟩)).mpr (.inl blank)
  exact h.elim (fun zero => (zero y hit).elim) id

theorem recenter_at (h : (∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) :
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine ⟨?_,h.2⟩
  intro k x y live
  have kt : ∃ t, Q k t := live.elim (fun ke => ke.symm ▸ (show ∃ t, Q e t from ⟨e,ee⟩)) id
  obtain ⟨u,v,p,q,all,rest⟩ := h.1 k x y kt
  exact ⟨u,v,p,q,all e ee,rest⟩

/-- The same two witnesses read back the contact at every unit. -/
theorem recenter_all (s : rax_solution Q e K L) (ee : Q e e) :
    (∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  have first := (table_necessary ⟨ee,K,L,s⟩).1
  obtain ⟨sym,_,whole⟩ := self_return_iff.mp (table_cells first)
  refine ⟨?_,recenter_return s ee⟩
  intro k x y live
  obtain ⟨u,v,p,q,contact,rest⟩ := first k x y (.inr live)
  refine ⟨u,v,p,q,?_,rest⟩
  intro i ii
  obtain ⟨U,V,t⟩ := (act_loop s ee).mpr ii
  have wh := (self_return_iff.mp (table_cells (table_necessary ⟨ii,U,V,t⟩).1)).2.2
  exact (contact.trans (raw_contact sym ee whole v u).symm).trans (raw_contact sym ii wh v u)

theorem recenter_unmarked :
    (∃ e K L, Q e e ∧ rax_solution Q e K L) ↔
    (∃ x y, Q x y) ∧
    (∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  constructor
  · rintro ⟨e,K,L,ee,s⟩
    exact ⟨⟨e,e,ee⟩,recenter_all s ee⟩
  rintro ⟨⟨x,y,xy⟩,h⟩
  obtain ⟨e,ee⟩ := recenter_mark h.2 xy
  obtain ⟨_,K,L,s⟩ := recenter_criterion.mpr (recenter_at h ee)
  exact ⟨e,K,L,ee,s⟩

end

/-! ## RHUnitRowSupply -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a i j k p q r t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

theorem unitrow_cells (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) :
    ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a :=
  self_return_iff.mpr ⟨unitrow_symmetry h,ee,(raw_whole (unitrow_symmetry h) ee).mpr
    ⟨unitrow_run h ee,unitrow_total h ee⟩⟩

theorem unitrow_point (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  have sym := unitrow_symmetry h
  apply reread_recognize sym (unitrow_total h ee)
  intro x a r
  constructor
  · intro za t xt
    obtain ⟨k,_,_,kk,kx,_⟩ := unitrow_cover h.2 xt
    obtain ⟨_,_,p,hit⟩ := unitrow_reach h.1 kk xt kx
    obtain ⟨i,ki⟩ := p.2.1.1 k
    have q := repeat_paired.mpr (sc_join (rb_shift_back (repeat_paired.mp p))
      (sc_swap sym (repeat_paired.mp p)))
    obtain ⟨j,ej⟩ := q.1.1 e
    have ix := sym _ _ ((p.2.2 hit ki).mp kk)
    exact za j (sym _ _ ((r.2.1 _ _ q i j ⟨k,hit,ki⟩ ej).mp ix))
  intro zx
  rcases r.2.2 with zero|⟨_,_,i,_,_,ix⟩
  · exact zero
  exact (zx i (sym _ _ ix)).elim

/-- All paired changes commute on rows. The input compared only
    the images of one row at each unit. -/
theorem unitrow_order (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) : hs_pair_order Q := by
  have cells := unitrow_cells h ee
  apply (reread_order cells).1.mp
  intro H G p y u v a eu yv
  exact (reread_equal cells).mp (unitrow_invariant h ee p eu yv) a

/-- The auxiliary unit and a completely arbitrary live reference
    can now be used together. No motion or solution is supplied. -/
theorem unitrow_first (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) :
    ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) := by
  have cells := unitrow_cells h ee
  exact table_return.mpr ⟨cells,cancel_fixed (unitrow_point h ee),
    (reread_directions cells).2.1.mpr (unitrow_orbit h),
    (reread_transpose cells).mpr (unitrow_order h ee)⟩

/-- The same witnesses work simultaneously for all units. -/
theorem unitrow_supply (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine ⟨?_,h.2⟩
  intro k x y live
  obtain ⟨t,kt⟩ := live
  obtain ⟨e,ee⟩ := recenter_mark h.2 kt
  obtain ⟨u,v,p,q,contact,rest⟩ := unitrow_first h ee k x y (.inr ⟨t,kt⟩)
  refine ⟨u,v,p,q,?_,rest⟩
  intro i ii
  have sym := unitrow_symmetry h
  have wh {j : X} (jj : Q j j) := (self_return_iff.mp (unitrow_cells h jj)).2.2
  exact (contact.trans (raw_contact sym ee (wh ee) v u).symm).trans (raw_contact sym ii (wh ii) v u)

end

/-! ## RHUnitRowReverse -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a i j k l p r t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- A reported entry has a preimage in the opposite order.
    Applying this observation twice ensures a blank-ended link
    at the original first endpoint. Returning on its reverse
    proves symmetry. No unit or reading law is used. -/
theorem unitrow_reverse (ret : ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ x y, Q x y → Q y x := by
  intro x y xy
  obtain ⟨_,_,z,_,_,_,zx⟩ := (ret x y x).mp xy
  obtain ⟨o,a,_,zero,left,_⟩ := (ret x x z).mp zx
  exact (ret x x y).mpr ⟨o,a,x,zero,left,recenter_rev left,xy⟩

theorem unitrow_reverse_iff :
    (∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ↔
    (∀ x y, Q x y → Q y x) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  constructor
  · intro ret
    have sym := unitrow_reverse ret
    exact ⟨sym,fun x y t => (Iff.intro (sym y t) (sym t y)).trans (ret x y t)⟩
  rintro ⟨sym,ret⟩ x y t
  exact (Iff.intro (sym t y) (sym y t)).trans (ret x y t)

/-- The reading comparison needs no extra check of the
    transposed contact at any transported pair. -/
theorem unitrow_joint :
    ((∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ↔
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  constructor
  · rintro ⟨back,ret⟩
    obtain ⟨sym,plain⟩ := unitrow_reverse_iff.mp ret
    refine ⟨?_,plain⟩
    intro k x kk
    obtain ⟨u,v,l,r,all⟩ := back k x kk
    refine ⟨u,v,l,r,?_⟩
    intro H G p i j ki xj
    exact ⟨(Iff.intro (sym j i) (sym i j)).trans (p.2.2 ki xj).symm,
      fun a => all H G p i j a ki xj⟩
  intro h
  refine ⟨?_,unitrow_reverse_iff.mpr ⟨unitrow_symmetry h,h.2⟩⟩
  intro k x kk
  obtain ⟨u,v,l,r,all⟩ := h.1 k x kk
  exact ⟨u,v,l,r,fun H G p i j a ki xj => (all H G p i j ki xj).2 a⟩

theorem unitrow_expand (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t :=
  unitrow_supply (unitrow_joint.mp h)

/-- Reversing the contact and restricting readings to unit rows
    changes none of the admissible relations, including the empty one. -/
theorem unitrow_equiv :
    ((∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ↔
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine ⟨?_,unitrow_expand⟩
  rintro ⟨back,ret⟩
  have sym : ∀ x y, Q x y → Q y x := by
    intro x y xy
    obtain ⟨e,ee⟩ := recenter_mark ret xy
    exact (self_return_iff.mp (table_cells (recenter_at ⟨back,ret⟩ ee).1)).1 x y xy
  refine ⟨?_,unitrow_reverse_iff.mpr ⟨sym,ret⟩⟩
  intro k x kk
  obtain ⟨u,v,l,r,_,all⟩ := back k k x ⟨k,kk⟩
  exact ⟨u,v,l,r,all⟩

end

/-! ## RHAxisReadReverse -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {o a b d k l r t x y z : X}
variable {h : X}
variable {R : X → X → Prop}

/-- The entering row can be replaced along any link with fixed
    first component, for an arbitrary test at the far endpoint. -/
theorem axisread_row (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧ R z x)
    (link : PairLink Q x k x y) : Contact.Row Q k y := by
  have go {a b t : X} (l : PairLink Q x a x b) (at' : Q a t) : Q b t := by
    obtain ⟨o,d,z,blank,left,rest⟩ := (h x a t).mp at'
    exact (h x b t).mpr ⟨o,d,z,blank,recenter_join (recenter_rev l) left,rest⟩
  exact fun _ => ⟨go link,go (recenter_rev link)⟩

/-- The endpoint has the input row. Symmetry follows before
    interpreting the extra test. -/
theorem axisread_reverse (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧ R z x) :
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine unitrow_reverse_iff.mpr ⟨?_,recenter_split.mpr ⟨?_,fun _ _ _ => axisread_row h⟩⟩
  · intro k t kt
    obtain ⟨_,_,z,_,l,r,tz,_⟩ := (h k k t).mp kt
    have kz := axisread_row h (recenter_join l r)
    obtain ⟨o,d,b,blank,left,right,zb,rest⟩ := (h t t z).mp tz
    exact (h t t k).mpr ⟨o,d,b,blank,left,right,(kz b).mpr zb,rest⟩
  intro x y t yt
  obtain ⟨o,d,_,blank,left,_⟩ := (h x y t).mp yt
  exact ⟨o,d,blank,left⟩

/-- Self-contact survives the change of name. -/
theorem axisread_probe (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧ R z x)
    (kk : Q k k) (x : X) : ∃ z, Contact.Row Q k z ∧ Q z z ∧ R z x := by
  obtain ⟨_,_,z,_,l,r,kz,test⟩ := (h x k k).mp kk
  have row := axisread_row h (recenter_join l r)
  exact ⟨z,row,(row z).mp kz,test⟩

end

/-! ## RHAxisReadRead -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {o a d i j k p t u v x z : X}
variable {h : X}
variable {A R H G : X → X → Prop}

/-- Read just the aligned inputs. Two equivalent names give
    equivalent images in every pair of tests. -/
theorem axisread_own (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    ∀ k x, Q k k → Contact.A Q k x → RawRead Q k k x x := by
  intro k x kk kx
  obtain ⟨z,kz,zz,test⟩ := axisread_probe (R:=fun z x => Q z z →
      (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) h kk x
  have zx := local_incidence (frame_direction.mpr
    (am_along (frame_direction.mp (local_incidence kx)) kz))
  refine ⟨kx,raw_self,?_⟩
  rcases (test zz).1 zx with zero|⟨_,_,i,p,zi,ix⟩
  · exact .inl zero
  obtain ⟨j,kj⟩ := p.1.1 k
  exact .inr ⟨_,_,j,p,kj,(contactlaw_image p kz kj zi x).mpr ix⟩

/-- The second point v is unconstrained in direction. The same x
    is the first component of the link and the column tested here. -/
theorem axisread_cycle (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    ∀ k x, Q k k → ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j v u := by
  intro k x kk
  obtain ⟨z,kz,zz,test⟩ := axisread_probe (R:=fun z x => Q z z →
      (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) h kk x
  obtain ⟨u,v,zu,uv,all⟩ := (test zz).2
  have ku := local_incidence (frame_direction.mpr
    (am_along (frame_direction.mp (local_incidence zu)) (am_rev kz)))
  have sym := unitrow_reverse (axisread_reverse (R:=fun z x => Q z z →
      (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) h)
  refine ⟨u,v,ku,raw_chain (raw_transpose sym (contactlaw_first kz))
    (raw_chain uv (contactlaw_first (am_rev kz))),?_⟩
  intro H G p i j ki xj
  obtain ⟨a,za⟩ := p.1.1 z
  exact raw_chain (contactlaw_first (contactlaw_image p kz ki za)) (all H G p a j za xj)

/-- Reproducing a cell and all its images through the same pair
    makes the full comparison invariant. -/
theorem axisread_preserve (cyc : ∀ k x, Q k k → ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j v u)
    (kk : Q k k) (p : Contact.Paired Q H G) (ki : H k i) (xj : G x j) :
    Contact.Match Q k x i j := by
  obtain ⟨_,_,_,_,all⟩ := cyc k x kk
  exact raw_chain (all Eq Eq (repeat_paired.mpr (sc_refl Q)) k x rfl rfl)
    (raw_flip (all H G p i j ki xj))

end

/-! ## RHAxisReadOpposite -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b d i j k m p t u v x y z : X}
variable {h : X}
variable {A R H G : X → X → Prop}

/-- A test carrying k to i and detecting u there gives an actual
    image of k at u. Its partner carries k to a row with the same
    contact as u. -/
theorem axisread_image (sym : ∀ x y, Q x y → Q y x)
    (kk : Q k k) (read : RawRead Q k k u u) :
    Origin Q u ∨ ∃ H G, Contact.Paired Q H G ∧ H k u := by
  rcases read.2.2 with zero|⟨_,_,i,p,ki,iu⟩
  · exact .inl zero
  obtain ⟨a,ka⟩ := p.2.1.1 k
  have au := (p.2.1.2.2 ka u).mp (local_incidence read.1)
  have row := ge_touch (frame_direction.mp au) (sym _ _ iu) (sym _ _ ((p.2.2 ki ka).mp kk))
  exact .inr ⟨_,_,reread_names (repeat_paired.mpr (sc_swap sym (repeat_paired.mp p))),a,ka,am_rev row⟩

/-- Pull back k along the partner. This produces an aligned opposite
    for every aligned name. -/
theorem axisread_opposite (sym : ∀ x y, Q x y → Q y x)
    (cyc : ∀ k x, Q k k → ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j v u)
    (kk : Q k k) (hit : Origin Q u ∨ ∃ H G, Contact.Paired Q H G ∧ H k u) :
    ∃ b, Contact.A Q k b ∧ Contact.Match Q u k k b := by
  rcases hit with zero|⟨_,_,p,ku⟩
  · exact ⟨u,.inr (fun ⟨t,_,ut⟩ => zero t ut),
      raw_chain (raw_transpose sym (reread_null (a:=k) (e:=u) sym zero zero).2.1)
        (reread_null (a:=u) (e:=k) sym zero zero).2.1⟩
  obtain ⟨b,bk⟩ := p.2.1.2.1 k
  exact ⟨b,(p.2.1.2.2 bk k).mpr (.inl am_refl),raw_flip (axisread_preserve cyc kk p ku bk)⟩

/-- An arbitrary opposite v can now be replaced by the aligned b
    simultaneously in all paired tests. This is equality of readings.
    There is no claim that v itself must lie on the axis. -/
theorem axisread_replace (sym : ∀ x y, Q x y → Q y x)
    (own : ∀ k x, Q k k → Contact.A Q k x → RawRead Q k k x x)
    (cyc : ∀ k x, Q k k → ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j v u) (kk : Q k k) (x : X) :
    ∃ u b, RawRead Q k k u u ∧ RawRead Q k u k b ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j b u := by
  obtain ⟨u,v,ku,uv,all⟩ := cyc k x kk
  have read := own k u kk ku
  have hit := axisread_image sym kk read
  obtain ⟨b,kb,ub⟩ := axisread_opposite sym cyc kk hit
  have change := raw_transpose sym (contactlaw_transport sym hit (raw_chain (raw_flip uv) ub))
  exact ⟨u,b,read,table_transfer (own k b kk kb) ub,
    fun H G p i j ki xj => raw_chain (all H G p i j ki xj) change⟩

theorem axisread_extract (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  have ret := axisread_reverse (R:=fun z x => Q z z →
      (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) h
  have own := axisread_own h
  refine ⟨?_,ret⟩
  intro k x kk
  obtain ⟨u,b,left,right,all⟩ :=
    axisread_replace (unitrow_reverse ret) own (axisread_cycle h) kk x
  refine ⟨u,b,left,right,?_⟩
  intro H G p i j a ki xj
  have m := all H G p i j ki xj
  exact ⟨fun ans => table_transfer (own k a kk ans.1) (raw_chain (raw_flip m) ans.2),
    fun ans => ⟨ans.1,raw_chain m ans.2.1⟩⟩

end

/-! ## RHAxisReadBack -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {o a d i j k l p r t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- The two simpler tests are also necessary. This step works
    before the construction of any solution or marked frame. -/
theorem axisread_necessary (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∀ k x, Q k k → Contact.A Q k x → RawRead Q k k x x) ∧
    ∀ k x, Q k k → ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j v u := by
  have joint := unitrow_joint.mp h
  have own (k x : X) (kk : Q k k) (kx : Contact.A Q k x) : RawRead Q k k x x := by
    obtain ⟨_,_,_,_,all⟩ := h.1 k x kk
    have read := (all Eq Eq (repeat_paired.mpr (sc_refl Q)) k x x rfl rfl).mp ⟨kx,raw_self⟩
    exact table_transfer read raw_self
  refine ⟨own,?_⟩
  intro k x kk
  obtain ⟨u,v,l,r,all⟩ := h.1 k x kk
  obtain ⟨a,read⟩ := unitrow_read joint kk x
  have vu := (all Eq Eq (repeat_paired.mpr (sc_refl Q)) k x a rfl rfl).mp ⟨read.1,read.2.1⟩
  exact ⟨u,v,l.1,r.2.1,fun H G p i j ki xj =>
    raw_chain ((all H G p i j a ki xj).mpr vu).2 (raw_flip vu.2.1)⟩

theorem axisread_back (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) := by
  obtain ⟨own,cyc⟩ := axisread_necessary h
  obtain ⟨sym,ret⟩ := unitrow_reverse_iff.mp h.2
  intro x k t
  constructor
  · intro kt
    obtain ⟨o,d,zero,l⟩ := (recenter_split.mp ret).1 x k t kt
    exact ⟨o,d,k,zero,l,recenter_rev l,sym _ _ kt,
      fun kk => ⟨fun kx => (own k x kk kx).2.2,cyc k x kk⟩⟩
  rintro ⟨o,d,z,zero,l,r,tz,_⟩
  exact (ret x k t).mpr ⟨o,d,z,zero,l,r,sym _ _ tz⟩

theorem axisread_iff :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ↔
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t :=
  ⟨axisread_extract,axisread_back⟩

end

/-! ## RHUnitRowCriterion -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a i j k t u v x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A H G : X → X → Prop}

/-- This forward route constructs the two outputs and agreement
    before using any theorem about a solution or the sum graph. -/
theorem unitrow_inputs (h : (∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨⟨x,y,xy⟩,back⟩ := h
  have full := unitrow_expand back
  exact ⟨recenter_mark full.2 xy,fun _ ee => recenter_inputs (recenter_at full ee)⟩

theorem unitrow_unmarked :
    (∃ e K L, Q e e ∧ rax_solution Q e K L) ↔
    (∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t :=
  recenter_unmarked.trans (and_congr Iff.rfl unitrow_equiv)

end

/-! ## RHAxisReadMotion -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a d i j k t u v x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A H G : X → X → Prop}

/-- The three original claims, before using any solution. -/
theorem axisread_inputs (h : (∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  unitrow_inputs ⟨h.1,axisread_extract h.2⟩

theorem axisread_criterion :
    (∃ e K L, Q e e ∧ rax_solution Q e K L) ↔
    (∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) :=
  unitrow_unmarked.trans (and_congr Iff.rfl axisread_iff.symm)

end

/-! ## RHUnitRowCubic -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d p r s t x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B C S H G : X → X → Prop}

/-- Both graphs are written directly in terms of contact and the
    projections. The second graph includes the pole convention. -/
theorem unitrow_formula (s : rax_solution Q e K L) (ee : Q e e) :
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b) := by
  intro add mul S C B
  have h := unitrow_equiv.mp (recenter_all s ee)
  have joint := unitrow_joint.mp h
  have run := unitrow_run joint ee
  have sym := unitrow_symmetry joint
  have val (x y z : X) : RawRead Q e y x z ↔ Contact.A Q e z ∧ Contact.Match Q y x e z :=
    ⟨fun r => ⟨r.1,r.2.1⟩,fun t => raw_of_match sym ee run t.1 t.2⟩
  obtain ⟨o,_,_,zo,_⟩ := hs_exact_equations s
  have plus (a x y : X) : IntrinsicSum Q a x y ↔ add a x y :=
    ⟨fun r => ⟨o,zo,(recenter_sum s ee o a x y zo).mpr r⟩,
      fun ⟨p,zp,r⟩ => (recenter_sum s ee p a x y zp).mp r⟩
  have cube (z b a : X) :
      (∃ c d r, IntrinsicSum Q e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a) ↔ S z b a :=
    exists_congr (fun c => exists_congr (fun _ => exists_congr
      (fun _ => and_congr (plus e z c) Iff.rfl)))
  obtain ⟨first,second⟩ := cancel_equation s ee
  constructor
  · intro x y a
    apply (first x y a).trans
    apply exists_congr
    intro z
    exact ⟨fun r => ⟨((val x y z).mp r.1).1,((val x y z).mp r.1).2,(cube z e a).mp r.2⟩,
      fun r => ⟨(val x y z).mpr ⟨r.1,r.2.1⟩,(cube z e a).mpr r.2.2⟩⟩
  intro x y b
  apply (second x y b).trans
  refine exists_congr (fun z => exists_congr (fun t => exists_congr (fun p => ?_)))
  have eq := and_congr (plus z t p) (or_congr (cube t b e)
    (and_congr (cube t e p) (Iff.rfl (a:=Origin Q b))))
  exact ⟨fun r => ⟨((val x y z).mp r.1).1,((val x y z).mp r.1).2,r.2.1,eq.mp r.2.2⟩,
    fun r => ⟨(val x y z).mpr ⟨r.1,r.2.1⟩,r.2.2.1,eq.mpr r.2.2.2⟩⟩

/-- Literal contact observations and full solutions give the same
    ordered graphs. No naming convention is used here. -/
theorem unitrow_graphs (s : rax_solution Q e K L) (ee : Q e e) :
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ x y z, hs_dual C x y z ↔ B x y z) ∧
    (∀ x y z, hs_dual B x y z ↔ C x y z) := by
  intro add mul S C B
  obtain ⟨first,second⟩ := unitrow_formula s ee
  have sol : rax_solution Q e C B :=
    cancel_graph s (fun x y a => (first x y a).symm) (fun x y b => (second x y b).symm)
  obtain ⟨_,_,_,_,_,_,_,unique,_⟩ := hs_exact_equations sol
  exact ⟨sol,fun _ _ => ⟨fun t => rax_same_mark t sol,fun g => cancel_graph sol g.1 g.2⟩,
    unique,hs_group_duality sol⟩

end

/-! ## RHUnitRowClosure -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d i j k r s t u v x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A B C R S U V H G : X → X → Prop}

theorem unitrow_readback (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ x y, Q x y ↔ Links L x y :=
  ((hs_input_faces s).mp s).resolve_left (fun eq => (hs_face_order s).1 ((eq e e).mp ee))

theorem unitrow_fold (s : rax_solution Q e K L) (ee : Q e e) :
    hs_member K L (((∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ∧
      (∀ x y, Q x y ↔ Links L x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ K x y a) ∧ (∀ x y b, V x y b ↔ L x y b)) ∧
      (∀ Z, Z ↔ hs_member K L Z)) := by
  have input := unitrow_unmarked.mp ⟨e,K,L,ee,s⟩
  exact (hs_member_rule s _).mp ⟨input,unitrow_readback s ee,hs_exact_repeat s,hs_member_rule s⟩

/-- Selection at all units from the two equalities and a single
    contact. The rules are independent of literal name uniqueness. -/
theorem unitrow_select (h : (∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    (rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ x y z, hs_dual C x y z ↔ B x y z) ∧
    (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ∧
      (∀ x y, Q x y ↔ Links B x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links C) ∨ Equivalent R (Links B)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ C x y a) ∧ (∀ x y b, V x y b ↔ B x y b)) ∧
      (∀ Z, Z ↔ hs_member C B Z)) := by
  obtain ⟨mark,atUnit⟩ := unitrow_inputs h
  refine ⟨mark,?_⟩
  intro e ee add mul S C B
  obtain ⟨_,K,L,s⟩ := normalize_criterion.mpr (atUnit e ee)
  have graphs := unitrow_graphs s ee
  have sol : rax_solution Q e C B := graphs.1
  obtain ⟨o,b,c,z,eb,bc,_,_,powers,_⟩ := hs_exact_equations sol
  have sum := recenter_sum sol ee
  exact ⟨graphs,unitrow_readback sol ee,⟨o,b,c,z,
    ⟨o,z,(sum o e e b z).mpr eb⟩,⟨o,z,(sum o b e c z).mpr bc⟩,powers⟩,
    unitrow_fold sol ee⟩

end

/-! ## RHAxisReadSelection -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d i j k r s t u v x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A B C R S U V H G : X → X → Prop}

/-- Recover the short criterion from the selected graphs. This
    direction does not take the original input proof as an argument. -/
theorem axisread_fold (s : rax_solution Q e K L) (ee : Q e e) :
    hs_member K L (((∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ∧
      (∀ x y, Q x y ↔ Links L x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ K x y a) ∧ (∀ x y b, V x y b ↔ L x y b)) ∧
      (∀ Z, Z ↔ hs_member K L Z)) := by
  have input := axisread_criterion.mp ⟨e,K,L,ee,s⟩
  exact (hs_member_rule s _).mp ⟨input,unitrow_readback s ee,hs_exact_repeat s,hs_member_rule s⟩

/-- The output equation a = b(1+z)^3 selects both graphs at every
    recovered unit. The third power is fixed up to the contact row. -/
theorem axisread_select (h : (∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    (rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ x y z, hs_dual C x y z ↔ B x y z) ∧
    (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ∧
      (∀ x y, Q x y ↔ Links B x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links C) ∨ Equivalent R (Links B)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ C x y a) ∧ (∀ x y b, V x y b ↔ B x y b)) ∧
      (∀ Z, Z ↔ hs_member C B Z)) := by
  obtain ⟨mark,all⟩ := unitrow_select ⟨h.1,axisread_extract h.2⟩
  refine ⟨mark,?_⟩
  intro e ee add mul S C B
  obtain ⟨graphs,links,powers,_⟩ := all e ee
  exact ⟨graphs,links,powers,axisread_fold graphs.1 ee⟩

end

/-! ## RHOpposed -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q H G A B P R : X → X → Prop}
variable {e f i j k t u v w x y z a b c d : X}

/-- One forward motion on the left and the partner read backwards
    on the right give two consecutive forward motions. -/
theorem opposed_twice (p : Contact.Paired Q H G) :
    (∀ u v, H i u → G v j → Q u v) ↔ (∀ u v, H i u → H u v → Q v j) := by
  constructor
  · intro back u v iu uv
    obtain ⟨w,wj⟩ := p.2.1.2.1 j
    exact (p.2.2 uv wj).mp (back u w iu wj)
  intro twice u v iu vj
  obtain ⟨w,uw⟩ := p.1.1 u
  exact (p.2.2 uw vj).mpr (twice u w iu uw)

/-- Separate horizontal return from the directional reading.
    A returned name can differ from the starting name. -/
theorem opposed_split (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    (∀ x y, Q x y → Q y x) ∧
    (∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ∧
    ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j := by
  let W := fun z x => (∀ t, Contact.A Q z t → ¬ Q x t) ∨
        ∃ H G, Contact.Paired Q H G ∧
          ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v
  have back : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧ PairLink Q x k d o ∧
      PairLink Q d o x z ∧ Q t z ∧ W z x := by
    intro x k t
    apply (h x k t).trans
    constructor
    · rintro ⟨o,d,z,zero,l,r,tz,test⟩
      exact ⟨o,d,z,zero,l,r,tz,test.imp_left (fun a y zy xy => zero y ((a y zy).mp xy))⟩
    rintro ⟨o,d,z,zero,l,r,tz,test⟩
    exact ⟨o,d,z,zero,l,r,tz,test.imp_left (fun a y zy =>
      ⟨fun xy => (a y zy xy).elim,fun oy => (zero y oy).elim⟩)⟩
  obtain ⟨sym,ret⟩ := unitrow_reverse_iff.mp (axisread_reverse back)
  refine ⟨sym,ret,?_⟩
  intro k x kk
  obtain ⟨z,kz,_,test⟩ := axisread_probe back kk x
  rcases test with quiet|⟨H,G,p,hit⟩
  · exact .inl (fun t kt => quiet t (local_incidence (frame_direction.mpr
      (am_along (frame_direction.mp (local_incidence kt)) kz))))
  refine .inr ⟨H,G,p,?_⟩
  intro A B q i j u v ki xj iu uv
  obtain ⟨a,za⟩ := q.1.1 z
  obtain ⟨b,ab⟩ := p.1.1 a
  obtain ⟨c,bc⟩ := p.1.1 b
  have ac := contactlaw_image p (contactlaw_image p (contactlaw_image q kz ki za) iu ab) uv bc
  exact (ac j).mpr ((opposed_twice p).mp
    (fun r s ar sj => hit A B q a j r s za xj ar sj) b c ab bc)

/-- A motion which sends the reference to a contact of x can
    serve at every simultaneous image. The same witness works
    for all relabellings. -/
theorem opposed_uniform (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j) (kk : Q k k)
    (p : Contact.Paired Q H G) (kb : H k b) (bx : Q b x)
    (sym : ∀ x y, Q x y → Q y x) :
    ∃ P R, Contact.Paired Q P R ∧
    ∀ A B, Contact.Paired Q A B → ∀ i u v, A k i → A b u → P i v → Contact.Row Q u v := by
  rcases read k x kk with quiet|⟨S,T,m,hit⟩
  · exact (quiet b ((p.1.2.2 kb k).mp (.inl am_refl)) (sym _ _ bx)).elim
  have pair := repeat_paired.mpr (sc_join (repeat_paired.mp m) (repeat_paired.mp m))
  refine ⟨_,_,pair,?_⟩
  rintro A B q i u v ki bu ⟨w,iw,wv⟩
  obtain ⟨j,xj⟩ := q.2.1.1 x
  have ku := (q.1.2.2 bu k).mp ((p.1.2.2 kb k).mp (.inl am_refl))
  have uv := (m.1.2.2 wv u).mp ((m.1.2.2 iw u).mp
    ((q.1.2.2 ki u).mp (local_incidence ku)))
  exact ge_touch (frame_direction.mp uv) ((q.2.2 bu xj).mp bx) (hit A B q i j w v ki xj iw wv)

/-- Changes agreeing on the reference have equal rows at every
    point reached from the reference. -/
theorem opposed_pin (sym : ∀ x y, Q x y → Q y x) (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j)
    (kk : Q k k) (p : Contact.Paired Q H G) (kb : H k b)
    (q : Contact.Paired Q A B) (r : Contact.Paired Q P R)
    (ki : A k i) (kj : P k j) (bu : A b u) (bv : P b v) (ij : Contact.Row Q i j) :
    Contact.Row Q u v := by
  obtain ⟨x,kx⟩ := p.2.1.1 k
  obtain ⟨_,_,m,all⟩ := opposed_uniform read kk p kb ((p.2.2 kb kx).mp kk) sym
  obtain ⟨a,ia⟩ := m.1.1 i
  obtain ⟨c,jc⟩ := m.1.1 j
  exact am_trans (all _ _ q _ _ _ ki bu ia)
    (am_trans (contactlaw_image m ij ia jc) (am_rev (all _ _ r _ _ _ kj bv jc)))

/-- Uniform positive contact forces the two orders to agree at k.
    The proof uses neither a prescribed group nor full cell agreement. -/
theorem opposed_exchange (sym : ∀ x y, Q x y → Q y x) (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j)
    (kk : Q k k) (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (kb : H k b) (ki : A k i) (bu : A b u) (iv : H i v) : Contact.Row Q u v := by
  obtain ⟨x,kx⟩ := p.2.1.1 k
  obtain ⟨_,_,m,all⟩ := opposed_uniform read kk p kb ((p.2.2 kb kx).mp kk) sym
  obtain ⟨a,ka⟩ := m.1.1 k
  obtain ⟨c,ic⟩ := m.1.1 i
  have ba := all Eq Eq (repeat_paired.mpr (sc_refl Q)) k b a rfl rfl ka
  exact am_trans (all _ _ q _ _ _ ki bu ic)
    (opposed_pin sym read kk q ki m p ka kb ic iv (am_rev ba))

theorem opposed_preserve (sym : ∀ x y, Q x y → Q y x) (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j)
    (kk : Q k k) (p : Contact.Paired Q H G) (ki : H k i) (xj : G x j) :
    Contact.Match Q k x i j := by
  intro A B q b c kb ic
  obtain ⟨d,bd⟩ := p.1.1 b
  exact (p.2.2 bd xj).trans (opposed_exchange sym read kk p q ki kb ic bd j).symm

/-- A quiet point on the reference direction must be blank.
    First find a covering unit e with a transverse test. The
    contact at k transports that test to the direction of k. -/
theorem opposed_blank (sym : ∀ x y, Q x y → Q y x)
    (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j)
    (kk : Q k k) (kx : Contact.A Q k x)
    (quiet : ∀ t, Contact.A Q k t → ¬ Q x t) : Origin Q x := by
  obtain ⟨e,f,i,ee,ek,fi,off⟩ := unitrow_cover ret kk
  obtain ⟨o,_,zero,_⟩ := (recenter_split.mp ret).1 k k k kk
  rcases read e k ee with miss|⟨H,G,p,hit⟩
  · exact (miss k ek kk).elim
  obtain ⟨u,eu⟩ := p.1.1 e
  obtain ⟨v,uv⟩ := p.1.1 u
  have vk := hit Eq Eq (repeat_paired.mpr (sc_refl Q)) e k u v rfl rfl eu uv
  have move := repeat_paired.mpr (sc_join (repeat_paired.mp p) (repeat_paired.mp p))
  have raw : RawRead Q e e k k := ⟨ek,raw_self,.inr ⟨_,_,v,move,⟨u,eu,uv⟩,vk⟩⟩
  obtain ⟨_,_,q,ek'⟩ := (axisread_image sym ee raw).resolve_left (fun z => z k kk)
  have ex := local_incidence ((q.1.2.2 ek' x).mpr (local_incidence kx))
  have eo : Contact.A Q e o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  have same : Contact.Agree Q e x o := fun t et =>
    ⟨fun xt => (quiet t (local_incidence ((q.1.2.2 ek' t).mp (local_incidence et))) xt).elim,
     fun ot => (zero t ot).elim⟩
  have edge := transit_edge (x:=x) (y:=x) fi off ee (fun _ _ => Iff.rfl) ex eo
    (fun _ _ => Iff.rfl) same
  have row := recenter_cancel ret (recenter_local ee edge)
  exact fun t xt => zero t ((row t).mp xt)

/-- Aligned detection is now a consequence. -/
theorem opposed_own (sym : ∀ x y, Q x y → Q y x)
    (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j)
    (kk : Q k k) (kx : Contact.A Q k x) :
    Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H k i ∧ Q i x := by
  rcases read k x kk with miss|⟨_,_,p,hit⟩
  · exact .inl (opposed_blank sym ret read kk kx miss)
  obtain ⟨u,ku⟩ := p.1.1 k
  obtain ⟨v,uv⟩ := p.1.1 u
  exact .inr ⟨_,_,v,repeat_paired.mpr (sc_join (repeat_paired.mp p) (repeat_paired.mp p)),
    ⟨u,ku,uv⟩,hit Eq Eq (repeat_paired.mpr (sc_refl Q)) k x u v rfl rfl ku uv⟩

/-- If an image of k hits both x and a, no test of k can
    distinguish those columns. -/
theorem opposed_column (p : Contact.Paired Q H G)
    (kb : H k b) (bx : Q b x) (ba : Q b a) : Contact.Match Q k x k a := by
  intro A B q i j ki kj
  have bi := local_incidence ((p.1.2.2 kb i).mp
    (local_incidence ((q.1.2.2 ki k).mp (.inl am_refl))))
  have ij := contactlaw_image q am_refl ki kj
  exact Iff.trans ⟨fun ix => (ge_touch (frame_direction.mp bi) bx ix a).mp ba,
    fun ia => (ge_touch (frame_direction.mp bi) ba ia x).mp bx⟩ (ij a)

/-- The two opposite readings come from the two legs of the same
    change. For silence use a blank obtained from horizontal return. -/
theorem opposed_pair (sym : ∀ x y, Q x y → Q y x)
    (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j)
    (kk : Q k k) (x : X) :
    ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧ Contact.Match Q k x v u := by
  rcases read k x kk with miss|⟨H,G,p,hit⟩
  · obtain ⟨o,_,zero,_⟩ := (recenter_split.mp ret).1 k k k kk
    refine ⟨o,o,.inr (fun ⟨t,_,ot⟩ => zero t ot),?_,?_⟩
    · exact raw_chain (raw_transpose sym (reread_null (a:=k) (e:=o) sym zero zero).2.1)
        (reread_null (a:=o) (e:=k) sym zero zero).2.1
    intro A B q i j ki _
    exact ⟨fun ix => (miss i ((q.1.2.2 ki k).mp (.inl am_refl)) (sym _ _ ix)).elim,
      fun jo => (zero j (sym _ _ jo)).elim⟩
  obtain ⟨r,kr⟩ := p.1.1 k
  obtain ⟨b,rb⟩ := p.1.1 r
  obtain ⟨u,ku⟩ := p.2.1.1 k
  obtain ⟨a,ua⟩ := p.2.1.1 u
  obtain ⟨v,vk⟩ := p.1.2.1 k
  have bx := hit Eq Eq (repeat_paired.mpr (sc_refl Q)) k x r b rfl rfl kr rb
  have ba := (p.2.2 rb ua).mp ((p.2.2 kr ku).mp kk)
  have m := repeat_paired.mp p
  have sq := repeat_paired.mpr (sc_join m m)
  have same := opposed_column sq (k:=k) (b:=b) ⟨r,kr,rb⟩ bx ba
  exact ⟨u,v,(p.2.1.2.2 ku k).mp (.inl am_refl),
    raw_flip (opposed_preserve sym read kk (repeat_paired.mpr (sc_swap sym m)) ku vk),
    raw_chain same (opposed_preserve sym read kk (repeat_paired.mpr (rb_shift_back m)) vk ua)⟩

/-- Recover the previous contact test before constructing the
    solution. Neither endpoint name needs to be unique. -/
theorem opposed_forward (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) := by
  obtain ⟨sym,ret,read⟩ := opposed_split h
  intro x k t
  constructor
  · intro kt
    obtain ⟨o,d,zero,l⟩ := (recenter_split.mp ret).1 x k t kt
    refine ⟨o,d,k,zero,l,recenter_rev l,sym _ _ kt,?_⟩
    intro kk
    obtain ⟨u,v,ku,uv,m⟩ := opposed_pair sym ret read kk x
    exact ⟨fun kx => opposed_own sym ret read kk kx,u,v,ku,uv,fun _ _ p _ _ ki xj =>
      raw_chain (raw_flip (opposed_preserve sym read kk p ki xj)) m⟩
  rintro ⟨o,d,z,zero,l,r,tz,_⟩
  exact (ret x k t).mpr ⟨o,d,z,zero,l,r,sym _ _ tz⟩

/-- Conversely, a detectable column is hit by some image of k.
    Take a root of that image. The same root works in every test. -/
theorem opposed_backward (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j := by
  have joint := unitrow_joint.mp (axisread_extract h)
  have sym := unitrow_symmetry joint
  intro k x kk
  obtain ⟨a,r⟩ := unitrow_read joint kk x
  rcases r.2.2 with blank|⟨_,_,b,p,kb,bx⟩
  · exact .inl ((reread_blank sym (unitrow_orbit joint) k k x a kk r).mp blank)
  have axis := frame_direction.mp ((p.1.2.2 kb k).mp (.inl am_refl))
  obtain ⟨H,G,c,pair,kc,cb⟩ := (repeat_roots sym kk (unitrow_run joint kk) b axis).resolve_left
    (fun z => z x bx)
  refine .inr ⟨H,G,repeat_paired.mpr pair,?_⟩
  intro A B q i j u v ki xj iu uv
  have same := unitrow_invariant joint kk q ki xj
  exact (same _ _ (repeat_paired.mpr (sc_join pair pair)) b v ⟨c,kc,cb⟩ ⟨u,iu,uv⟩).mp bx

/-- The very same test works at all live rows, including rows that
    miss themselves. The blank names both kinds of zero reading. -/
theorem opposed_all (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v) := by
  have joint := unitrow_joint.mp (axisread_extract h)
  have sym := unitrow_symmetry joint
  have read := opposed_backward h
  intro x k t
  constructor
  · intro kt
    obtain ⟨o,d,zero,l⟩ := (recenter_split.mp joint.2).1 x k t kt
    refine ⟨o,d,k,zero,l,recenter_rev l,sym _ _ kt,?_⟩
    obtain ⟨e,_,_,ee,ek,_⟩ := unitrow_cover joint.2 kt
    obtain ⟨_,_,p,ek'⟩ := unitrow_reach joint.1 ee kt ek
    obtain ⟨y,yx⟩ := p.2.1.2.1 x
    rcases read e y ee with miss|⟨H,G,m,hit⟩
    · left
      intro a ka
      obtain ⟨b,ba⟩ := p.1.2.1 a
      have ea := local_incidence ((p.1.2.2 ek' a).mpr (local_incidence ka))
      have eb := (p.1.2.2 ba e).mpr ea
      exact ⟨fun xa => (miss b eb (sym _ _ ((p.2.2 ba yx).mpr (sym _ _ xa)))).elim,
        fun oa => (zero a oa).elim⟩
    refine .inr ⟨H,G,m,?_⟩
    intro A B q i j u v ki xj iu vj
    have r := repeat_paired.mpr (sc_join (repeat_paired.mp p) (repeat_paired.mp q))
    exact (opposed_twice m).mpr
      (fun a b ia ab => hit _ _ r i j a b ⟨k,ek',ki⟩ ⟨x,yx,xj⟩ ia ab) u v iu vj
  rintro ⟨o,d,z,zero,l,r,tz,_⟩
  exact (joint.2 x k t).mpr ⟨o,d,z,zero,l,r,sym _ _ tz⟩

/-- Before selection the uniform comparison already gives the two
    outputs at a common frame, and the preservation used for selection. -/
theorem opposed_inputs (h : (∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  axisread_inputs ⟨h.1,opposed_forward h.2⟩

/-- This is the same selection at every unit, with the same two cubic
    graphs. Membership is obtained after the graphs have been recovered. -/
theorem opposed_select (h : (∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    (rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ x y z, hs_dual C x y z ↔ B x y z) ∧
    (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) ∧
      ∀ Z, Z ↔ hs_member C B Z) := by
  obtain ⟨mark,all⟩ := axisread_select ⟨h.1,opposed_forward h.2⟩
  refine ⟨mark,?_⟩
  intro e ee add mul S C B
  obtain ⟨graphs,links,powers,_⟩ := all e ee
  have recovered := opposed_all (axisread_criterion.mp ⟨e,C,B,ee,graphs.1⟩).2
  exact ⟨graphs,links,powers,(hs_member_rule graphs.1 _).mp ⟨recovered,hs_member_rule graphs.1⟩⟩

end

/-! ## RHBeforeSelection -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e : X}

section
variable (ret : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v))
include ret

/-- A contact anywhere suffices for a unit. Recognition of a row
    holds even without a positive entry or a decision about emptiness. -/
theorem before_selection_point :
    ((∃ x y, Q x y) ↔ ∃ e, Q e e) ∧
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  have live (h : ∃ x y, Q x y) := opposed_inputs ⟨h,ret⟩
  have point (h : ∃ x y, Q x y) :
      ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
    obtain ⟨⟨i,ii⟩,all⟩ := live h
    obtain ⟨sym,_,norm,_⟩ := all i ii
    exact normalize_point sym norm
  refine ⟨⟨fun h => (live h).1,fun ⟨i,ii⟩ => ⟨i,i,ii⟩⟩,?_⟩
  intro k x
  refine ⟨fun r => ⟨.inl r,fun t _ => r t⟩,?_⟩
  intro agree t
  exact ⟨fun xt => ((point ⟨x,t,xt⟩ k x).mpr agree t).mp xt,
         fun kt => ((point ⟨k,t,kt⟩ k x).mpr agree t).mpr kt⟩

/-- At every unit, derive the December 17 tests and the three motion
    laws together. The second mark is the same throughout. -/
theorem before_selection_at (ee : Q e e) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  have readings := unitrow_expand (axisread_extract (opposed_forward ret))
  have cells := table_cells (recenter_at readings ee).1
  have input := (opposed_inputs ⟨⟨e,e,ee⟩,ret⟩).2 e ee
  obtain ⟨sym,loop,reach,point,f,ff,see,each,forward⟩ := normalize_inputs input
  obtain ⟨rot,fe,inv,step,_⟩ := shared_motion
    ⟨sym,loop,reach,point,ff,see,each,forward⟩
  refine ⟨cells,f,ff,step,?_,each,(checkpoint_step.mp step).2,rot,fe,inv⟩
  have run := ((raw_whole sym loop).mp (self_return_iff.mp cells).2.2).1
  have one := spin_trials sym loop run rot fe step
  have quiet := (spin_quiet sym).mpr fe.1
  intro k x
  exact ((before_selection_point ret).2 k x).symm.trans
    (blank_same sym loop run ff quiet step one x k)

/-- The entire older input, with no appeal to existence, uniqueness
    or the rule for recording propositions in the solution. -/
theorem before_selection_tests (ee : Q e e) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) := by
  obtain ⟨cells,f,ff,step,turn,_⟩ := before_selection_at ret ee
  exact ⟨cells,f,ff,step,turn⟩

end

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
