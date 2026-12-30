import EntryComparison

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## RHReportResolve -/
section
variable {X : Type} {Q : X → X → Prop}
variable {o a b i j k p s t v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Point return being fixed supplies the self-test on each live
    direction. A silent answer supplies the very blank needed to
    interpret fixedness, so no blank is named in advance. -/
theorem report_internal (fixed : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (kt : Q k t) :
    ∃ v, Contact.A Q k v ∧ Q k v := by
  rcases resolve k k with hit|⟨o,z,same⟩
  · exact hit
  exact (report_silent ((step_fixed z).mp fixed) z
    (fun i ki h => z i ((same i ki).mp h)) t kt).elim

/-- No unit, nonconstant diagonal or common reading is needed to
    recover a representative from a positive test or a blank. -/
theorem report_build (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (fixed : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) :
    ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k) := by
  intro k t x kt
  rcases resolve k x with ⟨s,ks,xs⟩|⟨o,zero,same⟩
  · obtain ⟨v,sv,hit⟩ := report_internal fixed resolve (sym _ _ xs)
    exact ⟨v,report_hit sym gap kt ks xs sv hit⟩
  exact ⟨o,.inr (fun ⟨i,_,oi⟩ => zero i oi),same,
    fun kx => (same k (.inl am_refl)).mp (sym _ _ kx)⟩

/-- Recognition and fixedness coincide without assuming a blank
    when each reading resolves to a hit or an actual blank row. -/
theorem report_fixed (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) :
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ↔
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) := by
  refine ⟨?_,cancel_fixed⟩
  intro fixed k x
  refine ⟨fun row => ⟨.inl row,fun i _ => row i⟩,?_⟩
  rintro ⟨row|off,same⟩
  · exact row
  have z (j : X) (kj : Q k j) : False := by
    obtain ⟨v,kv,hit⟩ := report_internal fixed resolve kj
    exact off ⟨v,hit,(same v kv).mpr hit⟩
  exact fun i => same i (.inr (fun ⟨t,kt,_⟩ => z t kt))

/-- The converse needs no common reading and no composition law.
    Point comparisons alone give a decision between hit and blank. -/
theorem report_resolve (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (xi : Q x i) (miss : ¬ Q x x) :
    ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o := by
  have sym := sample_symmetric read
  have p := sample_normal read gap xi miss
  intro k y
  rcases echo_cases sym p xi k with zero|⟨b,kb⟩
  · rcases echo_cases sym p xi y with blank|⟨a,ya⟩
    · exact .inr ⟨y,blank,fun _ _ => Iff.rfl⟩
    exact .inl ⟨a,.inr (fun ⟨t,kt,_⟩ => zero t kt),ya⟩
  obtain ⟨v,kv,yv,_⟩ := read k b y kb
  rcases echo_cases sym p xi v with z|⟨j,vj⟩
  · exact .inr ⟨v,z,yv⟩
  obtain ⟨t,vt,dir,_⟩ := normalize_target sym p vj
  have kt := (dir k).mp kv
  exact .inl ⟨t,kt,(yv t kt).mpr vt⟩

/-- The original reporting requirement is equivalent to the boxed
    point law in this context. The comparison tests are explicit. -/
theorem report_iff (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) :
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ↔
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :=
  ⟨report_recognize,fun h => report_build sym gap (cancel_fixed h) resolve⟩

end

/-! ## RHReportBoundary -/
section
variable {X : Type} {Q : X → X → Prop}
variable {o i k s t x y z : X}
variable {A : X → X → Prop}

/-- The only information about a silent reading required by the
    local test is that the state contains an actual blank. -/
theorem report_null (sym : ∀ x y, Q x y → Q y x)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) (xi : Q x i) (miss : ¬ Q x x) :
    ∃ o, ∀ t, ¬ Q o t := by
  obtain ⟨y,xy,hit⟩ := report_internal (cancel_fixed point) resolve xi
  rcases xy with row|off
  · exact (miss ((row x).mp (sym _ _ hit))).elim
  obtain ⟨k,_,_,same⟩ := eq x y
  rcases resolve k x with ⟨s,ks,xs⟩|⟨o,z,_⟩
  · exact (off ⟨s,xs,(same s ks).mp xs⟩).elim
  exact ⟨o,z⟩

end

/-! ## RHReachBridge -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l r s t u v x y z : X}
variable {A : X → X → Prop}

/-- A reference silent at the unit serves as a common middle
    point for any two live members of the unit direction. -/
theorem reach_side (fork : ∀ a i x t, Contact.A Q e a → Q a i → Q x t →
      (∃ j, Q a j ∧ Q x j) ∨ Contact.A Q e x) (fs : Q f s) (away : ¬ Contact.A Q e f)
    (ai : Q a i) (xt : Q x t) (ea : Contact.A Q e a) :
    ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l := by
  rcases fork _ _ _ _ ea ai xt with ⟨j,aj,xj⟩|ex
  · exact ⟨a,j,j,aj,aj,aj,xj⟩
  obtain ⟨j,aj,fj⟩ := (fork _ _ _ _ ea ai fs).resolve_right away
  obtain ⟨l,xl,fl⟩ := (fork _ _ _ _ ex xt fs).resolve_right away
  exact ⟨f,j,l,aj,fj,fl,xl⟩

/-- Every two live rows are connected through at most two
    shared contacts. No global path has yet been constructed. -/
theorem reach_bridge (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) : ∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l := by
  have fork : ∀ a i x t, Contact.A Q e a → Q a i → Q x t →
      (∃ j, Q a j ∧ Q x j) ∨ Contact.A Q e x :=
    fun _ _ _ _ => reach_fork sym flat reg target bad resolve zero ee law eq
  obtain ⟨f,s,fs,same⟩ := eq e o
  have miss (b : X) (fb : Contact.A Q f b) (eb : Q e b) := zero b ((same b fb).mp eb)
  have away := reach_off sym flat reg target ee miss (.inl am_refl) (.inl am_refl) ee fs
  intro a i x t ai xt
  rcases fork _ _ _ _ (.inl am_refl) ee ai with ⟨j,ej,aj⟩|ea
  · rcases fork _ _ _ _ (.inl am_refl) ee xt with ⟨l,el,xl⟩|ex
    · exact ⟨e,j,l,aj,ej,el,xl⟩
    obtain ⟨z,l,r,xl,zl,zr,ar'⟩ := reach_side fork fs away xt ai ex
    exact ⟨z,r,l,ar',zr,zl,xl⟩
  exact reach_side fork fs away ai xt ea

/-- Move a single shared contact and its incident row by applying
    test transport to the two ends in order. -/
theorem reach_extend (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (ab : Contact.A Q a b)
    (bj : Q b j) (ai : Q a i) (xi : Q x i) :
    ∃ u s, SharedContact Q a b x u ∧ Q u s := by
  obtain ⟨s,is',bs⟩ := reg _ _ _ _ ai bj ab
  obtain ⟨u,xu,su⟩ := reg _ _ _ _ (sym _ _ xi) (sym _ _ bs) is'
  exact ⟨u,s,⟨xu,i,s,ai,xi,is',bs,sym _ _ su⟩,sym _ _ su⟩

/-- At every pair of live parameters on one direction, the point
    formula has an output for every input, including blanks. -/
theorem reach_total (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t)
    (span : ∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l) (ab : Contact.A Q a b)
    (ai : Q a i) (bj : Q b j) (x : X) :
    ∃ u, ContactPath Q a b x u := by
  rcases cases x with blank|⟨t,xt⟩
  · exact ⟨x,fun _ => Iff.rfl,.inl ⟨blank,blank⟩⟩
  obtain ⟨z,r,l,ar',zr,zl,xl⟩ := span _ _ _ _ ai xt
  obtain ⟨c,d,one,cd⟩ := reach_extend sym reg ab bj ar' zr
  obtain ⟨u,s,two,us⟩ := reach_extend sym reg one.1 cd zl xl
  have line := flat _ _ _ _ xt us two.1
  exact ⟨u,fun k => ⟨fun kx => local_incidence ((line k).mp (local_incidence kx)),
    fun ku => local_incidence ((line k).mpr (local_incidence ku))⟩,.inr ⟨z,c,one,two⟩⟩

/-- The shortened gap law implies the former coverage law. The
    exchange test at e is not used. -/
theorem reach_gap (sym : ∀ x y, Q x y → Q y x)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k := by
  have flat := reach_flat sym gap
  have reg := reach_transfer sym gap
  have target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v :=
    fun _ _ => report_internal (cancel_fixed point) resolve
  have span : ∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l := by
    obtain ⟨x,t,xt,no⟩ := bad
    obtain ⟨o,z⟩ := report_null sym point resolve eq xt no
    exact reach_bridge sym flat reg target ⟨x,t,xt,no⟩ resolve z ee law eq
  intro k y t s kt ys off
  obtain ⟨a,ya,keep⟩ := gap k y t s kt ys off
  refine ⟨a,ya,?_,keep⟩
  have ak := local_incidence ((ya.1 k).mp (.inr off))
  rcases ya.2 with ⟨blank,_⟩|⟨_,_,_,_,_,i,_,_,_,_,ai⟩
  · exact (blank s ys).elim
  exact reach_total sym flat reg (reach_cases point resolve) span ak ai kt

end

/-! ## RHSharedInverse -/
section
variable {X : Type} {Q P : X → X → Prop}
variable {e a b c i j k m n p q r s t u v x y z : X}
variable {h : X}
variable {A B R : X → X → Prop}

/-- The shared tests for two comparisons give two pairs of forward
    relations. If their composite returns the mark, propagate this
    equality. One preimage of the mark allows the opposite order.
    This proves coverage, direction reflection and contact reflection. -/
theorem shared_inverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (p : KeepsShared Q e a) (q : KeepsShared Q e c)
    (ue : ContactPath Q e a u e) (ei : ContactPath Q e a e i)
    (ij : ContactPath Q e c i j) (je : ContactPath Q e c j e) :
    Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a) := by
  let P := ContactPath Q e c
  let R := SharedColumn Q e c
  let A (x z : X) := ∃ y, P x y ∧ P y z
  let B (x z : X) := ∃ y, R x y ∧ R y z
  have m := shared_send sym p
  have n : Transmits Q A B := inward_chain (shared_send sym q) (shared_send sym q)
  have back := inward_both sym loop (b:=a) m.1 (inward_chain m n) ⟨i,ei,j,ij,je⟩
  obtain ⟨v,r,er,rv⟩ := n.1 e
  have uv := back.1 ⟨e,ue,r,er,rv⟩
  have eu : A e u := ⟨r,er,inward_name rv (fun t => (uv t).symm)⟩
  have forth := inward_both sym loop (b:=a) m.1 (inward_chain n m) ⟨u,eu,ue⟩
  refine ⟨⟨m.1,?_,fun h => h.1⟩,⟨m.2.1,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨r,xr⟩ := n.1 x
    obtain ⟨s,rs⟩ := m.1 r
    exact ⟨r,inward_name rs (fun t => (forth.1 ⟨r,xr,rs⟩ t).symm)⟩
  · intro x
    obtain ⟨r,xr⟩ := n.2.1 x
    obtain ⟨s,rs⟩ := m.2.1 r
    exact ⟨r,shared_name sym rs (fun t => (forth.2 ⟨r,xr,rs⟩ t).symm)⟩
  · intro x y xy k
    refine ⟨xy.1 k,?_⟩
    intro ky
    obtain ⟨z,yz⟩ := n.2.1 y
    have kz := (n.2.2.2.1 yz).1 k ky
    exact frame_direction.mpr (am_along (frame_direction.mp kz)
      (am_rev (back.2 ⟨y,xy,yz⟩)))
  intro x y r s xr ys
  refine ⟨m.2.2.2.2 xr ys,?_⟩
  intro rs
  obtain ⟨i,ri⟩ := n.1 r
  obtain ⟨j,sj⟩ := n.2.1 s
  have xj := (back.1 ⟨r,xr,ri⟩ j).mpr (n.2.2.2.2 ri sj rs)
  exact sym _ _ ((back.2 ⟨s,ys,sj⟩ x).mpr (sym _ _ xj))

/-- Every comparison used to witness the single-sided unit test
    thus has a genuine partner, constructed from the first slot. -/
theorem shared_pair (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → SharedReturn Q e x)
    (p : KeepsShared Q e a) (ue : ContactPath Q e a u e) :
    Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a) := by
  obtain ⟨i,ei⟩ := p.1 e
  rcases axis i ((ei.1 e).mp (.inl (fun _ => Iff.rfl))) with z|⟨_,_,q,ij,je⟩
  · obtain ⟨v,_,iv,_⟩ := p.2 e e e i i loop loop ei ei
    exact (z v iv).elim
  exact shared_inverse sym loop p q ue ei ij je

end

/-! ## RHSharedAxis -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e a b i j k l m n p r s t u v x y z : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- A paired forward comparison always passes the two-row test.
    This implication needs neither symmetry nor a unit contact. -/
theorem shared_forget (p : SendsContacts Q e a b) : KeepsShared Q e a := by
  constructor
  · intro x
    obtain ⟨u,_,xu,_⟩ := p.1 x
    exact ⟨u,xu⟩
  intro x y t u v xt yt xu yv
  obtain ⟨_,s,_,ts⟩ := p.1 t
  exact ⟨s,fun k => (ts.1 k).mp,p.2 _ _ _ _ xu ts xt,p.2 _ _ _ _ yv ts yt⟩

/-- The comparison parameter need not have been named canonically.
    Use the actual images of e in the two recovered slots. -/
theorem shared_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) :
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ↔
    (∀ x, Contact.A Q e x → ReachesUnit Q e x) := by
  constructor
  · intro axis x ex
    rcases axis x ex with z|⟨a,u,p,xu,ue⟩
    · exact .inl z
    have pair := shared_pair sym loop axis p ue
    obtain ⟨i,ei⟩ := pair.1.1 e
    obtain ⟨j,ej⟩ := pair.2.1.1 e
    have cover (t : X) : ContactPath Q e e t t := by
      obtain ⟨_,h⟩ := p.1 t
      exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl h
    have r := incidence_return.mpr (incidence_pair sym cover pair ei ej)
    exact .inr ⟨i,j,u,⟨r.1,fun l m n k h g => (r.2.2 l m n k h g).mp⟩,
      incidence_lift pair ei xu (cover x),incidence_lift pair ei ue (cover u)⟩
  intro axis x ex
  rcases axis x ex with z|⟨a,_,u,p,xu,ue⟩
  · exact .inl z
  exact .inr ⟨a,u,shared_forget p,xu,ue⟩

end

/-! ## RHNormalizeAxis -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f a b c d i p q r s t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- The return test at every self-contact is forced. Re-index the
    one available path at e and use the derived second step. -/
theorem normalize_shared (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (loop : Q e e) : ∀ x, Contact.A Q e x → SharedReturn Q e x := by
  intro x ex
  have cover := normalize_cover sym p loop
  rcases (cover x).2 with ⟨z,_⟩|⟨_,_,_,_,t,_,_,xt,_⟩
  · exact .inl z
  obtain ⟨a,v,_,h,xa,ae⟩ := normalize_loop sym p loop ex xt
  obtain ⟨i,ei⟩ := h.1 e
  have eq := normalize_rebase sym cover h ei
  refine .inr ⟨i,a,⟨fun y => (h.1 y).imp (fun u => (eq y u).mpr),?_⟩,
    (eq x a).mpr xa,(eq a e).mpr ae⟩
  intro b c d r s bd cd br cs
  exact h.2 b c d r s bd cd ((eq b r).mp br) ((eq c s).mp cs)

theorem normalize_axis (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q) (loop : Q e e) :
    ∀ x, Contact.A Q e x → PathAxis Q e x :=
  (inward_axis sym loop).mp ((shared_axis sym loop).mp (normalize_shared sym p loop))

/-- Every contact in the second direction is detected using paths
    anchored at the first. No local displacement or turn enters. -/
theorem normalize_visible (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (loop : Q e e) (ff : Q f f) :
    ∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i := by
  intro x fx miss t xt
  rcases incidence_reach (normalize_axis sym p ff) fx with z|⟨_,_,r,h⟩
  · exact z t xt
  have q := repeat_paired.mpr (sc_swap sym (repeat_paired.mp r))
  obtain ⟨a,ea⟩ := q.1.1 e
  obtain ⟨i,fi⟩ := q.1.1 f
  have cover := normalize_cover sym p loop
  exact miss a i (incidence_lift q ea ea (cover e)) (incidence_lift q ea fi (cover f))
    ((q.2.2 fi h).mp ff)

end

/-! ## RHDiagScale -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f a b i j k l m n p q r s t u v w x y z : X}
variable {g h : X}
variable {A B H G : X → X → Prop}

/-- Paired commutation moves a comparison to the inverse partner.
    This is where cyclicity under products enters the construction. -/
theorem diag_scale (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (pair : sc_pair Q H G) (xy : H x y) (vu : G v u)
    (m : Contact.Match Q u s t x) : Contact.Match Q v s t y := by
  intro A B test i j vi tj
  have back := rb_shift_back (sc_swap sym pair)
  obtain ⟨a,at'⟩ := back.1.1 t
  obtain ⟨b,ab⟩ := test.1.1 a
  obtain ⟨l,jl⟩ := back.1.1 j
  have bl := comm back (repeat_paired.mp test) at' ab tj jl
  have read := m _ _ (repeat_paired.mpr (sc_join back (repeat_paired.mp test)))
    i b ⟨v,vu,vi⟩ ⟨a,at',ab⟩
  exact read.trans ((bl x).trans ((sc_swap sym pair).2.2 jl xy))

theorem diag_extend (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (comm : hs_pair_order Q)
    (pair : sc_pair Q H G) (xy : H x y) (vu : G v u)
    (xu : PathTurn Q f e x u) : PathTurn Q f e y v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have axis := normalize_axis sym norm ee
  refine ⟨(spin_quiet sym).mp (spin_silent sym pair xy vu ((spin_quiet sym).mpr xu.1)),?_⟩
  intro p q pf qe pq
  exact (incidence_match sym ee axis).mp (diag_scale sym comm pair xy vu
    ((incidence_match sym ee axis).mpr (xu.2 p q pf qe pq)))

/-- A comparison at the reference pins the image of any axial
    input a, including the blank. It gives every comparison at b. -/
theorem diag_axial (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (ff : Q f f)
    (comm : hs_pair_order Q)
    (fj : Contact.A Q f j) (jj : Q j j) (ea : Contact.A Q e a) (fb : Contact.A Q f b)
    (m : Contact.Match Q b j e a) (n : Contact.Match Q j s t e) :
    Contact.Match Q b s t a := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  rcases echo_cases sym norm ee a with z|⟨i,ai⟩
  · have zb : Origin Q b := by
      intro l bl
      obtain ⟨_,_,g,h⟩ := echo_move sym norm bl
        ((echo_line sym norm ff fb bl j).mp fj) jj
      obtain ⟨u,eu⟩ := g.1.1 e
      exact z u (sym _ _ ((m _ _ (repeat_paired.mpr g) j u h eu).mp jj))
    intro A B test i k bi _
    have zi := (sc_origin (repeat_paired.mp test) bi).mp zb
    exact ⟨fun h => (zi s h).elim,fun h => (z k (sym _ _ h)).elim⟩
  obtain ⟨_,_,g,h⟩ := echo_move sym norm ee ea ai
  obtain ⟨w,bw⟩ := g.2.1.1 b
  obtain ⟨y,ey⟩ := g.2.1.1 e
  have wj := (m _ _ (repeat_paired.mpr (sc_swap sym g)) w y bw ey).mpr
    (sym _ _ ((g.2.2 h ey).mp ee))
  have fw := frame_direction.mpr ((g.2.1.2.2 bw f).mp (frame_direction.mp fb))
  have jw := ge_touch (frame_direction.mp ((echo_line sym norm ff fj jj w).mp fw)) jj wj
  exact diag_scale sym comm g h bw (spin_change jw n)

end

/-! ## RHEchoMatch -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f b i j k m p q r s t u x y : X}
variable {g h : X}
variable {A H G : X → X → Prop}

/-- A paired test that keeps one contact in its first slot
    fixes every row. The fixed point need not be a unit. -/
theorem echo_pin (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (r : Contact.Paired Q H G) (xi : H x i) (yj : H y j)
    (xt : Q x t) (it : Q i t) : Contact.Row Q y j := by
  have q := repeat_paired.mp r
  have m : Transmits Q H G :=
    ⟨r.1.1,r.2.1.1,fun h => ⟨fun k => (r.1.2.2 h k).mp,(sc_origin q h).mp⟩,
      fun h => ⟨fun k => (r.2.1.2.2 h k).mp,(sc_origin (sc_swap sym q) h).mp⟩,
      fun h g => (r.2.2 h g).mp⟩
  have row := ge_touch (q.1.aligned xi) xt it
  exact inward_fixed sym (b:=x) (fun u => ⟨u,echo_cover sym p xt u⟩) m xi row yj

theorem echo_hits (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (xt : Q x t) (ys : Q y s) : Contact.Match Q x t y s := by
  intro H G r i j xi yj
  exact ⟨fun it => (echo_pin sym p r xi yj xt it s).mp ys,
    fun js => (echo_pin sym p r yj xi ys js t).mp xt⟩

theorem echo_run (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ee : Q e e) (fe : ∀ b, Contact.A Q f b → ¬ Q e b) :
    Contact.Reproduce Q e :=
  (lift_square sym ee (fun all => fe e (local_incidence (all f)) ee)).mpr
    (incidence_roots (normalize_axis sym p ee))

end

/-! ## RHCornerCollapse -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l r s t u v x y z : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- Idempotence at e leaves just one live row on the first axis.
    Solve x ⊕ e = z and x ⊕ b = e. Then
    x ⊕ b = (x ⊕ x) ⊕ b = x ⊕ (x ⊕ b) = z. -/
theorem corner_thin (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (dd : Q d d) (ez : Contact.A Q e z) (zl : Q z l) : Contact.Row Q z e := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨x,h⟩ := corner_left r zero ee ff fe probe join de df ez zl
  rcases echo_cases sym norm ee x with empty|⟨s,xs⟩
  · exact diag_unique r both de df h (corner_zero r empty ee fe de df)
  obtain ⟨_,_,pair,ex⟩ := echo_move sym norm ee h.1 xs
  have idemp := corner_pair sym pair ex ex ex ((corner_cell r ee ff both de df).mp dd)
  obtain ⟨_,g⟩ := corner_right r zero ee ff fe probe join de df h.1 xs
    (.inl (fun _ => Iff.rfl)) ee
  exact diag_unique r both de df (corner_assoc r ee assoc xs g idemp h) g

/-- A collapse on one axis propagates to every live direction. -/
theorem corner_radial (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (thin : ∀ i j, Contact.A Q e i → Q i j → Contact.Row Q i e)
    (ks : Q k s) (kt : Contact.A Q k t) (tu : Q t u) : Contact.Row Q k t := by
  obtain ⟨_,_,pair,move⟩ := echo_move sym norm ks kt tu
  obtain ⟨i,ei⟩ := pair.1.1 e
  obtain ⟨j,ej⟩ := pair.2.1.1 e
  have ie := thin i j (frame_direction.mpr (pair.1.aligned ei)) ((pair.2.2 ei ej).mp ee)
  exact echo_pin sym norm (repeat_paired.mpr pair) ei move ee ((ie e).mpr ee)

/-- Every contact in this case starts from a self-contacting row.
    The conclusion makes no reference to marks. -/
theorem corner_loops (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (thin : ∀ i j, Contact.A Q e i → Q i j → Contact.Row Q i e)
    (xt : Q x t) : Q x x := by
  obtain ⟨v,xv,dir,_⟩ := normalize_target sym norm xt
  have row := corner_radial sym norm ee thin xt ((dir x).mp (.inl (fun _ => Iff.rfl)))
    (sym _ _ xv)
  exact (row x).mpr (sym _ _ xv)

/-- The four possible pairs of readings exhaust the entire table,
    including the possibility of repeated names. -/
theorem corner_rows (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (thin : ∀ i j, Contact.A Q e i → Q i j → Contact.Row Q i e)
    (x : X) : Contact.Row Q x o ∨ Contact.Row Q x e ∨ Contact.Row Q x f ∨ Contact.Row Q x d := by
  have read {k} (kk : Q k k) (y : X) (yk : Q y k) (xt : ∃ t, Contact.A Q k t ∧ Q x t) :
      Contact.Agree Q k x y := by
    obtain ⟨t,kt,h⟩ := xt
    have row := corner_radial sym norm ee thin kk kt (sym _ _ h)
    exact (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ ((row x).mpr (sym _ _ h))) yk)
  rcases probe e x with first|miss
  · rcases probe f x with second|silent
    · exact .inr (.inr (.inr (both _ _ (read ee d de first) (read ff d df second))))
    exact .inr (.inl (both _ _ (read ee e ee first)
      (fun t ft => ⟨fun h => (silent t ft h).elim,fun h => (fe t ft h).elim⟩)))
  rcases probe f x with second|silent
  · exact .inr (.inr (.inl (both _ _ (fun t et => ⟨fun h => (miss t et h).elim,
      fun h => (echo_quiet sym norm ee fe et (.inl (fun _ => Iff.rfl)) (sym _ _ h)).elim⟩)
      (read ff f ff second))))
  exact .inl (both _ _ (fun t et => ⟨fun h => (miss t et h).elim,fun h => (zero t h).elim⟩)
    (fun t ft => ⟨fun h => (silent t ft h).elim,fun h => (zero t h).elim⟩))

end

/-! ## RHCornerBoolean -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k r t u v x y : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- The collapsed table has precisely the intersection rule on
    two bits. Repeated names do not affect the formula. -/
theorem corner_boolean (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (de : Q d e) (df : Q d f) (dd : Q d d)
    (rows : ∀ x, Contact.Row Q x o ∨ Contact.Row Q x e ∨ Contact.Row Q x f ∨ Contact.Row Q x d)
    (x y : X) :
    Q x y ↔ (Q x e ∧ Q y e) ∨ (Q x f ∧ Q y f) := by
  have ef := fe f (.inl (fun _ => Iff.rfl))
  rcases rows x with h|h|h|h
  · exact ⟨fun xy => (zero y ((h y).mp xy)).elim,fun b => b.elim
      (fun a => (zero e ((h e).mp a.1)).elim) (fun a => (zero f ((h f).mp a.1)).elim)⟩
  · exact ⟨fun xy => .inl ⟨(h e).mpr ee,sym _ _ ((h y).mp xy)⟩,fun b => b.elim
      (fun a => (h y).mpr (sym _ _ a.2)) (fun a => (ef ((h f).mp a.1)).elim)⟩
  · exact ⟨fun xy => .inr ⟨(h f).mpr ff,sym _ _ ((h y).mp xy)⟩,fun b => b.elim
      (fun a => (ef (sym _ _ ((h e).mp a.1))).elim) (fun a => (h y).mpr (sym _ _ a.2))⟩
  have xe := (h e).mpr de
  have xf := (h f).mpr df
  rcases rows y with g|g|g|g
  · exact ⟨fun xy => (zero x ((g x).mp (sym _ _ xy))).elim,fun b => b.elim
      (fun a => (zero e ((g e).mp a.2)).elim) (fun a => (zero f ((g f).mp a.2)).elim)⟩
  · exact ⟨fun _ => .inl ⟨xe,(g e).mpr ee⟩,fun _ => sym _ _ ((g x).mpr (sym _ _ xe))⟩
  · exact ⟨fun _ => .inr ⟨xf,(g f).mpr ff⟩,fun _ => sym _ _ ((g x).mpr (sym _ _ xf))⟩
  exact ⟨fun _ => .inl ⟨xe,(g e).mpr de⟩,
    fun _ => (h y).mpr (sym _ _ ((g d).mpr dd))⟩

/-- No assumption of a fifth row, a turn or a negative scalar.
    The same joint tests give a complete constructive alternative. -/
theorem corner_alternative (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    ((∀ x y, Q x y → Q x x) ∧
      (∀ x, Contact.Row Q x o ∨ Contact.Row Q x e ∨ Contact.Row Q x f ∨ Contact.Row Q x d) ∧
      (∀ x y, Q x y ↔ (Q x e ∧ Q y e) ∨ (Q x f ∧ Q y f))) ∨
    (¬ Q d d ∧ ∃ c, Q c e ∧ ∀ t, Contact.A Q d t → ¬ Q c t) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  rcases corner_split r zero ee ff fe probe join both de df assoc with dd|h
  · have thin (i j : X) (ei : Contact.A Q e i) (ij : Q i j) :=
      corner_thin r zero ee ff fe probe join both de df assoc dd ei ij
    have rows := corner_rows sym norm zero ee ff fe probe both de df thin
    exact .inl ⟨fun _ _ => corner_loops sym norm ee thin,rows,
      corner_boolean sym zero ee ff fe de df dd rows⟩
  exact .inr ⟨(corner_iff r zero ee ff fe probe join both de df assoc).mp h,h⟩

end

/-! ## RHDiagCorner -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k p r t u v w x y : X}
variable {h : X}
variable {A B H G : X → X → Prop}

/-- At the contact column of e, agreement at d alone separates.
    Pull both inputs back to the second axis. -/
theorem diag_column (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (de : Q d e) (df : Q d f)
    (ce : Q c e) (we : Q w e) (same : Contact.Agree Q d c w) : Contact.Row Q c w := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨a,fa,ca⟩ := echo_self sym p zero ff (probe f c)
  obtain ⟨b,fb,wb⟩ := echo_self sym p zero ff (probe f w)
  have ac := diag_unit r zero ee fe de df fa ce ca
  have bw := diag_unit r zero ee fe de df fb we wb
  have ab := echo_separate sym p (sym _ _ df) fa fb
    (((lift_equality.mp eq).2 d a b c w ac bw).mpr same)
  exact lift_two_axes eq c w ((frame_directional sym).mpr (rb_shift_meet sym ce we))
    (fun i fi => (ca i fi).trans ((ab i).trans (wb i fi).symm))

/-- At every paired image of the diagonal, its perpendicular answer
    pulls back to the same row. No commutation has yet been used. -/
theorem diag_pull (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (de : Q d e) (df : Q d f)
    (dc : PathTurn Q f e d c) (pair : sc_pair Q G H) (dx : G d x)
    (xv : PathTurn Q f e x v) (vw : H v w) : Contact.Row Q c w := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have ce := ((incidence_match sym ee (normalize_axis sym p ee)).mpr (dc.2 f e ff ee fe) Eq Eq (repeat_paired.mpr (sc_refl Q))
    c f rfl rfl).mpr (sym _ _ df)
  obtain ⟨b,fb⟩ := pair.2.1.1 f
  have we := ((incidence_match sym ee (normalize_axis sym p ee)).mpr
    (xv.2 f e ff ee fe) _ _ (repeat_paired.mpr (sc_swap sym pair)) w b vw fb).mpr
    (sym _ _ ((pair.2.2 dx fb).mp df))
  have dw := (spin_quiet sym).mp
    (spin_silent sym (rb_shift_back pair) dx vw ((spin_quiet sym).mpr xv.1))
  exact diag_column r zero ee ff fe probe eq de df ce we (fun t dt =>
    ⟨fun h => (dc.1 t dt h).elim,fun h => (dw t dt h).elim⟩)

/-- Agreement on one positive cell forces two paired changes
    to agree everywhere on rows. -/
theorem diag_pin (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (left : sc_pair Q H G) (right : sc_pair Q A B)
    (xi : H x i) (xj : A x j) (it : Q i t) (jt : Q j t)
    (ya : H y a) (yb : A y b) : Contact.Row Q a b :=
  echo_pin sym p (repeat_paired.mpr (sc_join (rb_shift_back left) right))
    ⟨x,xi,xj⟩ ⟨y,ya,yb⟩ it jt

end

/-! ## RHDiagOrder -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {h : X}
variable {A B H G : X → X → Prop}

/-- The two orders of arbitrary paired changes are detected at one
    positive entry. Only the diagonal direction needs turn tests.
    At the normalized points ordinary silence suffices. -/
theorem diag_order (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (de : Q d e) (df : Q d f)
    (pencil : ∀ p, Q p f → ∃ q, Q q e ∧ ∀ t, Contact.A Q p t → ¬ Q q t)
    (turn : ∀ x, Contact.A Q d x → ∃ v, PathTurn Q f e x v) : hs_pair_order Q := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have axis := normalize_axis sym p ee
  obtain ⟨c,dc⟩ := turn d (.inl (fun _ => Iff.rfl))
  intro H G A B y a b l m pair other ya ab yl lm
  obtain ⟨i,id'⟩ := other.2.1.2.1 d
  have off : ¬ Contact.A Q i f := by
    intro h
    have fd := frame_direction.mpr ((other.2.1.2.2 id' f).mp
      (frame_direction.mp (local_incidence h)))
    exact fe d fd (sym _ _ de)
  obtain ⟨s,is',fs⟩ := join i f off
  obtain ⟨q,qe,sq⟩ := pencil s (sym _ _ fs)
  obtain ⟨t,st⟩ := other.1.1 s
  have td := (other.2.2 st id').mp (sym _ _ is')
  obtain ⟨x,dx⟩ := pair.2.1.1 d
  obtain ⟨v,xv⟩ := turn x (frame_direction.mpr (pair.2.1.aligned dx))
  obtain ⟨w,vw⟩ := pair.1.1 v
  have cw := diag_pull r zero ee ff fe probe eq de df dc (sc_swap sym pair) dx xv vw
  obtain ⟨u,su⟩ := pair.1.1 s
  obtain ⟨k,uk⟩ := other.1.1 u
  obtain ⟨j,tj⟩ := pair.1.1 t
  obtain ⟨n,cn⟩ := other.1.1 c
  obtain ⟨z,wz⟩ := other.1.1 w
  have nq := ((incidence_match sym ee axis).mpr (dc.2 s q (sym _ _ fs) qe sq)
    _ _ (repeat_paired.mpr other) n t cn st).mpr td
  have zq := (rw_pair_congr other cn wz cw q).mp nq
  have kx := ((incidence_match sym ee axis).mpr (xv.2 s q (sym _ _ fs) qe sq)
    _ _ (repeat_paired.mpr (sc_join pair other)) z k ⟨w,vw,wz⟩ ⟨u,su,uk⟩).mp zq
  exact diag_pin sym p (sc_join pair other) (sc_join other pair)
    ⟨u,su,uk⟩ ⟨t,st,tj⟩ kx ((pair.2.2 tj dx).mp td) ⟨a,ya,ab⟩ ⟨l,yl,lm⟩

end

/-! ## RHDiagProducts -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e a b i j k l m r t u v x : X}
variable {g h : X}
variable {A B H G : X → X → Prop}

/-- Reading a path with the reference sent to a and then testing b
    gives the same row as exchanging a and b. This point comparison
    is equivalent to the full order law for paired changes. -/
theorem diag_products (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e) : hs_pair_order Q ↔
    ∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have axis := normalize_axis sym norm ee
  constructor
  · intro comm a b u v ea eb bu av
    obtain ⟨_,g⟩ := incidence_extend sym ee axis ea
    obtain ⟨_,h⟩ := incidence_extend sym ee axis eb
    exact comm (repeat_paired.mp (incidence_return.mp h)) (repeat_paired.mp (incidence_return.mp g))
      eb bu ea av
  intro cycle H G A B x i j l m pair other xi ij xl lm
  obtain ⟨a,ea⟩ := pair.1.1 e
  obtain ⟨b,eb⟩ := other.1.1 e
  obtain ⟨u,au⟩ := other.1.1 a
  obtain ⟨v,bv⟩ := pair.1.1 b
  have cover := echo_cover sym norm ee
  have vu := cycle a b v u (incidence_lift (repeat_paired.mpr pair) ea ea (cover e))
    (incidence_lift (repeat_paired.mpr other) eb eb (cover e))
    (incidence_lift (repeat_paired.mpr pair) ea bv (cover b))
    (incidence_lift (repeat_paired.mpr other) eb au (cover a))
  obtain ⟨t,et⟩ := (sc_join pair other).2.1.1 e
  have ut := ((sc_join pair other).2.2 ⟨a,ea,au⟩ et).mp ee
  exact diag_pin sym norm (sc_join pair other) (sc_join other pair)
    ⟨a,ea,au⟩ ⟨b,eb,bv⟩ ut ((vu t).mpr ut) ⟨i,xi,ij⟩ ⟨l,xl,lm⟩

end

/-! ## RHDiagReading -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i k m r t x y z : X}
variable {g h : X}
variable {A H G : X → X → Prop}

/-- Every live reference has access to its entire direction by
    paired changes, including rows without self-contact. -/
theorem diag_reach (sym : ∀ x y, Q x y → Q y x) (norm : Normalizes Q)
    (kt : Q k t) (a : X) (ka : Contact.A Q k a) :
    Origin Q a ∨ ∃ H G, sc_pair Q H G ∧ H k a := by
  rcases echo_cases sym norm kt a with z|⟨i,ai⟩
  · exact .inl z
  exact .inr (echo_move sym norm kt ka ai)

/-- Total cell reproduction precedes both displacements and turns.
    For a blank second input the whole comparison reads the blank. -/
theorem diag_whole (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) : WholeReading Q e := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have run := echo_run sym norm ee fe
  have off : ¬ ∀ t, Contact.A Q e t := fun all => fe e (local_incidence (all f)) ee
  refine (raw_whole sym ee).mpr ⟨run,?_⟩
  intro x y
  rcases echo_cases sym norm ee y with blank|⟨i,yi⟩
  · exact ⟨o,raw_of_match sym ee run (.inr (fun ⟨t,_,ot⟩ => zero t ot))
      (fun _ _ _ a b _ _ => ⟨fun h => (blank a (sym _ _ h)).elim,
        fun h => (zero b (sym _ _ h)).elim⟩)⟩
  have vis : sx_quiet Q y x ∨ ∃ H G i, sc_pair Q H G ∧ H y i ∧ Q x i := by
    rcases probe y x with ⟨t,yt,xt⟩|miss
    · obtain ⟨_,_,g,h⟩ := echo_move sym norm yi yt (sym _ _ xt)
      exact .inr ⟨_,_,t,g,h,xt⟩
    exact .inl ((spin_quiet sym).mpr miss)
  obtain ⟨a,ea,m⟩ := spin_name sym ee off run zero ee vis
  exact ⟨a,raw_of_match sym ee run ea m⟩

/-- At a point contacting e, a raw value on the first axis is
    exactly the projection in that point's direction. -/
theorem diag_read (sym : ∀ x y, Q x y → Q y x) (norm : Normalizes Q)
    (ee : Q e e) (whole : WholeReading Q e) (ke : Q k e) (ea : Contact.A Q e a) :
    Contact.Match Q k x e a ↔ Contact.Agree Q k x a := by
  have unit := early_unit_match sym ee whole ke ea
  have test := spin_agree (x:=x) (y:=a) sym (diag_reach sym norm ke)
  exact ⟨fun m => test.mp (raw_chain m (raw_flip unit)),
    fun h => raw_chain (test.mpr h) unit⟩

end

/-! ## RHDiagLeft -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i k l m r s t u v w x y z : X}
variable {h : X}
variable {A B : X → X → Prop}

/-- The unit step adds one to the first argument of a comparison
    at any s contacting e. The shared direction d transfers the
    argument to the other slot without assuming conjugate additivity. -/
theorem diag_left (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (de : Q d e) (df : Q d f)
    (whole : WholeReading Q e) (se : Q s e)
    (xy : LocalStep Q e f x y) (wz : LocalStep Q e f w z)
    (m : RawRead Q e x s w) : Contact.Match Q y s e z := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have run := echo_run sym norm ee fe
  have h := (spin_quiet sym).mpr fe
  have reach := diag_reach sym norm ff
  obtain ⟨a,ea,xa⟩ := echo_project sym norm zero se (probe s x)
  obtain ⟨b,fb,ab⟩ := echo_project sym norm zero df (probe d a)
  obtain ⟨i,ai⟩ := (lift_equality.mp eq).1 a
  obtain ⟨k,bk⟩ := (lift_equality.mp eq).1 b
  have ei := diag_axis r ee fe (lift_two_axes eq) ea ai
  have ez := diag_axis r ee fe (lift_two_axes eq) m.1 wz
  obtain ⟨ke,keep⟩ := spin_step_axis sym ee run h eq reach fb bk
  have fd := diag_unit r zero ee fe de df (.inl (fun _ => Iff.rfl)) de
    ((frame_directional sym).mpr (rb_shift_meet sym df ff))
  have same {u v l : X} (el : Contact.A Q e l)
      (su : Contact.Agree Q s u l) (dv : Contact.Agree Q d l v) :
      Contact.Match Q u s v d :=
    raw_transpose sym (raw_chain ((diag_read sym norm ee whole se el).mpr su)
      (raw_flip ((diag_read sym norm ee whole de el).mpr (fun t dt => (dv t dt).symm))))
  have bd : Contact.Match Q b d k f := by
    have df' := (frame_directional sym).mpr (rb_shift_meet sym df ff)
    have bf := (spin_agree sym reach).mpr keep
    refine raw_chain ?_ (raw_transpose sym bf)
    intro A B pair u v bu bv
    have fu := (pair.1.2.2 bu f).mp fb
    exact (show Q u d ↔ Q u f from ⟨fun t => sym _ _ ((df' u fu).mp (sym _ _ t)),
      fun t => sym _ _ ((df' u fu).mpr (sym _ _ t))⟩).trans
      (sc_row (repeat_paired.mp pair) bu bv f)
  have kf := raw_chain (raw_flip (raw_chain (same ea xa ab) bd)) m.2.1
  have read := (diag_read sym norm ee whole ke m.1).mp kf
  have up := (lift_equality.mp eq).2
  have kd := (diag_read sym norm ee whole ke ez).mpr ((up k f w d z fd wz).mp read)
  exact raw_chain (same ei ((up s x a y i xy ai).mp xa) ((up d a b i k ai bk).mp ab)) kd

end

/-! ## RHDiagReverse -/
section
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k m n p q r t u v x y : X}
variable {g h : X}
variable {A H G : X → X → Prop}

/-- A single incidence at the common test supplies the missing
    predecessor. This uses no perpendicular motion. -/
theorem diag_predecessor (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (de : Q d e) (df : Q d f)
    (ce : Q c e) (dc : ∀ t, Contact.A Q d t → ¬ Q c t) :
    ∃ n, Contact.A Q e n ∧ LocalStep Q e f n o := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨b,fb,cb⟩ := echo_self sym p zero ff (probe f c)
  obtain ⟨n,en,bn⟩ := echo_project sym p zero de (probe d b)
  have eo : Contact.A Q e o := .inr (fun ⟨i,_,oi⟩ => zero i oi)
  exact ⟨n,en,d,de,df,fun t ft => ⟨fun h => (echo_quiet sym p ee fe en ft h).elim,
    fun h => (zero t h).elim⟩,n,b,c,o,en,fun _ _ => Iff.rfl,fb,
    fun t dt => (bn t dt).symm,ce,fun t ft => (cb t ft).symm,eo,
    fun t dt => ⟨fun h => (zero t h).elim,fun h => (dc t dt h).elim⟩,fun _ _ => Iff.rfl⟩

/-- Reflection of every comparison follows from the restricted
    forward tests and one silent entry on the common direction. -/
theorem diag_reflect (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (test : ∀ k x a u v, Q k e → (k = d ∨ Contact.A Q f x) → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (ce : Q c e) (dc : ∀ t, Contact.A Q d t → ¬ Q c t) :
    ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have total := echo_step r zero ee ff fe probe join
  have run := echo_run sym p ee fe
  have h := (spin_quiet sym).mpr fe
  have send := diag_agreement r zero ee ff fe probe join both de df test
  have m := cancel_forward sym total (fun k x a u v ke fa =>
    send k x a u v ke ((cancel_axis sym ee run total both h).mp fa))
  obtain ⟨n,en,no⟩ := diag_predecessor r zero ee ff fe probe de df ce dc
  obtain ⟨N,g,_,left⟩ := cancel_left sym ee run zero m h both en no
  have rows := cancel_alias total g.1 left
  have vis (x : X) : sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f := by
    rcases probe f x with ⟨t,ft,xt⟩|miss
    · obtain ⟨_,_,q,move⟩ := echo_move sym p ff ft (sym _ _ xt)
      obtain ⟨i,ix⟩ := q.2.1.2.1 x
      exact .inr ⟨_,_,i,rb_shift_back (sc_swap sym q),ix,((sc_swap sym q).2.2 ix move).mpr xt⟩
    exact .inl ((spin_quiet sym).mpr miss)
  have proxy := step_proxy sym ee run zero rows h vis ff m
  have direct : ∀ {k x y u v}, Q k e → LocalStep Q e f x u → LocalStep Q e f y v →
      (Same Q k x y ↔ Same Q k u v) := step_reflect sym ee run rows h m proxy
  refine lift_equality.mpr ⟨total,?_⟩
  intro k x y u v xu yv
  have eq := step_all (k:=k) sym ee run rows ff h vis m direct xu yv
  exact (frame_directional sym).trans (eq.trans (frame_directional sym).symm)

end

/-! ## RHDiagPencil -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b c d i j k l m n p q r t u v w x y z : X}
variable {h : X}
variable {A B T H G : X → X → Prop}

/-- Each row meeting f is a translate of f by its own e reading. -/
theorem diag_translate (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f)) (pf : Q p f) :
    ∃ a, Contact.A Q e a ∧ Contact.Agree Q e p a ∧ AxisSum Q f o a f p := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have total := (lift_equality.mp eq).1
  have oe := step_unit ee zero sym total ((spin_quiet sym).mpr fe)
  obtain ⟨a,ea,pa⟩ := step_project total p
  obtain ⟨y,M,m,oa,fy⟩ := axis_sum_total sym ee zero (echo_run sym norm ee fe)
    slide oe (frame_direction.mp ea) f
  have fo : Contact.Agree Q e f o := fun t et =>
    ⟨fun h => (echo_quiet sym norm ee fe et (.inl (fun _ => Iff.rfl)) (sym _ _ h)).elim,
      fun h => (zero t h).elim⟩
  have ya := (frame_directional sym).mpr
    ((m.toParallel.compare (fun z => z e ee) fy oa).mp ((frame_directional sym).mp fo))
  have fp := (frame_directional sym).mpr (rb_shift_meet sym ff pf)
  have keep := (frame_directional sym).mpr (m.along fy)
  have yp := lift_two_axes eq y p (fun t et => (ya t et).trans (pa t et).symm)
    (fun t ft => (keep t ft).symm.trans (fp t ft))
  exact ⟨a,ea,pa,axis_sum_move sym ⟨M,m,oa,fy⟩ am_refl am_refl yp⟩

/-- A normalized test perpendicular to p always exists. Pull the blank
    back through the translate giving p, then join that predecessor to f. -/
theorem diag_pencil (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f)) (pf : Q p f) :
    ∃ q, Q q e ∧ ∀ t, Contact.A Q p t → ¬ Q q t := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨_,_,_,_,m,_,fp⟩ := diag_translate r zero ee ff fe eq slide pf
  obtain ⟨n,no⟩ := m.toParallel.onto o
  have aux : ∃ q, Q q e ∧ Contact.Agree Q q f n := by
    rcases probe e n with ⟨i,_,ni⟩|miss
    · have en := (spin_axis sym ee (echo_run sym norm ee fe) eq ((spin_quiet sym).mpr fe)).mp
        (show sx_quiet Q f n from fun t ft nt => zero t ((m.along no t ft).mp nt))
      obtain ⟨k,nk,fk⟩ := join n f (echo_off sym norm ee fe en (.inl (fun _ => Iff.rfl)) ni ff)
      obtain ⟨_,_,pair,h⟩ := echo_move sym norm ee en ni
      obtain ⟨q,qk⟩ := pair.2.1.2.1 k
      have qe := sym _ _ ((pair.2.2 h qk).mpr nk)
      exact ⟨q,qe,echo_read sym norm qe (frame_direction.mpr (pair.2.1.aligned qk)) fk nk⟩
    exact ⟨e,ee,fun t et => ⟨fun h =>
      (echo_quiet sym norm ee fe et (.inl (fun _ => Iff.rfl)) (sym _ _ h)).elim,
      fun h => (miss t et h).elim⟩⟩
  obtain ⟨q,qe,fn'⟩ := aux
  have po := (frame_directional sym).mpr
    ((m.toParallel.compare (fun z => z e qe) fp no).mp ((frame_directional sym).mp fn'))
  have qp : ∀ t, Contact.A Q q t → ¬ Q p t := fun t qt h => zero t ((po t qt).mp h)
  exact ⟨q,qe,fun t pt h => echo_quiet sym norm pf qp pt (.inl (fun _ => Iff.rfl)) (sym _ _ h)⟩

/-- A scaling taking e to its predecessor exchanges the two.
    Apply the scaled unit step in reverse and compare its input at zero. -/
theorem diag_flip (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (slide : Slide Q f (LocalStep Q e f))
    (single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v)
    (oe : LocalStep Q e f o e) (no : LocalStep Q e f n o)
    (pair : sc_pair Q H G) (en : H e n) (ny : H n y) : Contact.Row Q y e := by
  obtain ⟨b,ob⟩ := pair.1.1 o
  have zb := (sc_origin pair ob).mp zero
  have bo : SameRow Q b o := fun t => ⟨fun h => (zb t h).elim,fun h => (zero t h).elim⟩
  have sum := axis_sum_pair sym zero pair (show AxisSum Q f o e n o from ⟨_,slide,oe,no⟩) en ny ob
  obtain ⟨z,zy⟩ := slide.toParallel.onto y
  have zb' := single (show AxisSum Q f o n y z from ⟨_,axis_slide_back slide,no,zy⟩) sum
  exact pmx_row sym (pmx_of slide.toParallel) zy oe (am_trans zb' bo)

/-- Apply the predecessor scaling at an arbitrary normalized pair.
    The two orders of applying it and the scale taking e to a agree. -/
theorem diag_negative (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v)
    (comm : hs_pair_order Q) (no : LocalStep Q e f n o)
    (pair : sc_pair Q H G) (en : H e n) (fj : H f j)
    (pf : Q p f) (qe : Q q e) (pq : ∀ t, Contact.A Q p t → ¬ Q q t) :
    Contact.Match Q j q p e := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨a,ea,pa,T,m,oa,fp⟩ := diag_translate r zero ee ff fe eq slide pf
  have aj : Contact.A Q f j := frame_direction.mpr (pair.1.aligned fj)
  rcases echo_cases sym norm ee a with blank|⟨i,ai⟩
  · have row := lift_two_axes eq p f (fun t et => ⟨fun h => (blank t ((pa t et).mp h)).elim,
      fun h => (echo_quiet sym norm ee fe et (.inl (fun _ => Iff.rfl)) (sym _ _ h)).elim⟩)
      ((frame_directional sym).mpr (rb_shift_meet sym pf ff))
    have pj := (echo_line sym norm ff (show Contact.A Q f p from .inl row) pf j).mp aj
    intro A B test l k jl pk
    have pl := (test.1.2.2 jl p).mp pj
    have fk := (test.1.2.2 pk f).mp (.inl row)
    exact ⟨fun h => (pq l pl (sym _ _ h)).elim,fun h => (fe k fk (sym _ _ h)).elim⟩
  have oe := step_unit ee zero sym (lift_equality.mp eq).1 ((spin_quiet sym).mpr fe)
  obtain ⟨_,_,sc,ha⟩ := echo_move sym norm ee ea ai
  obtain ⟨b,nb⟩ := sc.1.1 n
  obtain ⟨w,ow⟩ := sc.1.1 o
  have zw := (sc_origin sc ow).mp zero
  have sum := axis_sum_pair sym zero sc (show AxisSum Q f o e n o from ⟨_,slide,oe,no⟩) ha nb ow
  obtain ⟨z,bz⟩ := m.toParallel.total b
  have row := single (show AxisSum Q f o a b z from ⟨T,m,oa,bz⟩) sum
  have qp : ∀ t, Contact.A Q q t → ¬ Q p t := fun t qt h =>
    echo_quiet sym norm qe pq qt (.inl (fun _ => Iff.rfl)) (sym _ _ h)
  have pz : Contact.Agree Q q p z := fun t qt =>
    ⟨fun h => (qp t qt h).elim,fun h => (zw t ((row t).mp h)).elim⟩
  have fb := (frame_directional sym).mpr ((m.toParallel.compare (fun z => z e qe) fp bz).mpr
    ((frame_directional sym).mp pz))
  obtain ⟨y,ny⟩ := pair.1.1 n
  obtain ⟨u,bu⟩ := pair.1.1 b
  obtain ⟨v,yv⟩ := sc.1.1 y
  have ye := diag_flip sym zero slide single oe no pair en ny
  have va := rw_pair_congr sc yv ha ye
  have uv := comm sc pair nb bu ny yv
  have ju := (diag_pair sym pair fj bu).mpr fb
  have ja : Contact.Agree Q q j a := fun t qt => (ju t qt).trans ((uv t).trans (va t))
  have same : Contact.Match Q j q a q := raw_transpose sym
    (fun _ _ test _ _ qi qk => (hs_read_aligned sym ((frame_directional sym).mp ja)
      ((repeat_paired.mp test).1.aligned qi)).trans
        (sc_row (repeat_paired.mp test) qi qk a))
  have eqe := (frame_directional sym).mpr (rb_shift_meet sym qe ee)
  apply raw_chain same
  intro A B test l k al pk
  have el := (test.1.2.2 al e).mp ea
  have kl := (diag_pair sym (repeat_paired.mp test) pk al).mpr pa
  exact (show Q l q ↔ Q l e from
    ⟨fun h => sym _ _ ((eqe l el).mp (sym _ _ h)),fun h => sym _ _ ((eqe l el).mpr (sym _ _ h))⟩).trans
      (kl e (.inl (fun _ => Iff.rfl))).symm

/-- The perpendicular image of the unit is the f reading of the second
    corner. The diagonal comparison proves that this image contacts itself. -/
theorem diag_first (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v)
    (comm : hs_pair_order Q) (de : Q d e) (df : Q d f)
    (ce : Q c e) (dc : ∀ t, Contact.A Q d t → ¬ Q c t) :
    ∃ j, Contact.A Q f j ∧ Q j j ∧ LocalStep Q e f j c ∧ PathTurn Q f e e j := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have run := echo_run sym norm ee fe
  have quiet := (spin_quiet sym).mpr fe
  have proj := fun x => echo_self sym norm zero ff (probe f x)
  obtain ⟨j,fj,cj⟩ := proj c
  have jc := diag_unit r zero ee fe de df fj ce cj
  obtain ⟨n,en,no⟩ := diag_predecessor r zero ee ff fe probe de df ce dc
  have oe := step_unit ee zero sym (lift_equality.mp eq).1 quiet
  have live : ¬ Origin Q n := by
    intro blank
    have ne : Contact.Agree Q e n o := fun t _ =>
      ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩
    have bad := ((lift_equality.mp eq).2 e n o o e no oe).mp ne
    exact zero e ((bad e (.inl (fun _ => Iff.rfl))).mpr ee)
  obtain ⟨_,_,pair,h⟩ := (contact_reach sym ee run (frame_direction.mp en)).resolve_left live
  obtain ⟨i,fi⟩ := pair.1.1 f
  have fo := (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ df) (sym _ _ de))
  have ni := (diag_pair sym pair fi h).mpr fo
  have nj := ((lift_equality.mp eq).2 d n j o c no jc).mpr
    (fun t dt => ⟨fun h => (zero t h).elim,fun h => (dc t dt h).elim⟩)
  have ij := echo_separate sym norm (sym _ _ df) (frame_direction.mpr (pair.1.aligned fi)) fj
    (fun t dt => (ni t dt).trans (nj t dt))
  have compare := fun p q (pf : Q p f) (qe : Q q e) (pq : ∀ t, Contact.A Q p t → ¬ Q q t) =>
    spin_change ij (diag_negative r zero ee ff fe eq slide single comm no pair h fi pf qe pq)
  have hit := (compare d c df ce dc Eq Eq (repeat_paired.mpr (sc_refl Q)) j d rfl rfl).mpr de
  refine ⟨j,fj,(cj j fj).mp (sym _ _ hit),jc,fun t et h =>
    echo_quiet sym norm ee fe et fj (sym _ _ h),?_⟩
  intro p q pf qe pq
  exact (incidence_match sym ee (normalize_axis sym norm ee)).mp (compare p q pf qe pq)

end

/-! ## RHDiagSlide -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b k l m n p r s t u v w x y z : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- A change preserving comparisons at live directions is enough
    for the forward test restricted to the unit column. -/
theorem diag_forward (h : ContactForward Q f M) : StepForward Q e f M :=
  ⟨h.1,fun ke _ xu av => h.2.1 (fun z => z e ke) xu av,h.2.2⟩

/-- Inverting at the blank supplies predecessors everywhere. -/
theorem diag_slide (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (en : Contact.A Q e n) (no : LocalStep Q e f n o) : Slide Q f (LocalStep Q e f) := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have run := echo_run sym p ee fe
  have h := (spin_quiet sym).mpr fe
  have both := lift_two_axes eq
  have m := diag_forward (e:=e) (lift_step sym eq)
  obtain ⟨N,g,_,left⟩ := cancel_left sym ee run zero m h both en no
  obtain ⟨w,ow⟩ := g.1 o
  have wo := step_input (fun t _ => left n o w no ow t) (fun t _ => left n o w no ow t) no
  refine ⟨⟨m.1,?_,?_⟩,m.2.2⟩
  · intro y
    obtain ⟨x,yx⟩ := g.1 y
    obtain ⟨z,xz⟩ := m.1 x
    have yz := cancel_identity sym ee run zero m.1 both (fun _ => cancel_axis sym ee run m.1 both h)
      (cancel_then g m) ⟨w,ow,wo⟩ ⟨x,yx,xz⟩
    exact ⟨x,step_output xz (fun t => (yz t).symm)⟩
  intro k x y u v _ xu yv
  exact (frame_directional sym).symm.trans (((lift_equality.mp eq).2 k x y u v xu yv).trans
    (frame_directional sym))

/-- Rigidity of a displacement with specified value at the blank,
    without a perpendicular action or any commutative law. -/
theorem diag_single (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (ab : AxisSum Q f o a x u) (ac : AxisSum Q f o a x v) : SameRow Q u v := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have run := echo_run sym p ee fe
  have h := (spin_quiet sym).mpr fe
  have both := lift_two_axes eq
  have total := (lift_equality.mp eq).1
  obtain ⟨M,m,ma,mx⟩ := ab
  obtain ⟨N,n,na,nx⟩ := ac
  obtain ⟨b,bu⟩ := n.toParallel.onto u
  have s := axis_slide_chain m (axis_slide_back n)
  have g := diag_forward (Q:=Q) (e:=e) (f:=f) (M:=fun x z => ∃ y, M x y ∧ N z y)
    ⟨s.toParallel.total,fun nk h l => (s.toParallel.compare nk h l).mp,s.along⟩
  have xb := cancel_identity sym ee run zero total both
    (fun _ => cancel_axis sym ee run total both h) g ⟨a,ma,na⟩ ⟨u,mx,bu⟩
  exact pmx_row sym (pmx_of n.toParallel) bu nx (am_rev xb)

end

/-! ## RHDiagAddition -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i k m n p q r t u v x y z : X}
variable {g h : X}
variable {A H G : X → X → Prop}

/-- Invert the unit displacement just once. Equivariance and the
    newly established order law give one negation for the whole axis. -/
theorem diag_negate (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (comm : hs_pair_order Q) :
    ∃ H G, sc_pair Q H G ∧ ∀ x y, Contact.A Q e x → H x y → AxisSum Q f o x y o := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have run := echo_run sym p ee fe
  have quiet := (spin_quiet sym).mpr fe
  have oe := step_unit ee zero sym slide.toParallel.total quiet
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  have en := (cancel_axis sym ee run slide.toParallel.total (lift_two_axes eq) quiet).mp
    (show sx_quiet Q f n from fun t ft h => zero t ((slide.along no t ft).mp h))
  have row {x} (zx : Origin Q x) : SameRow Q o x :=
    fun t => ⟨fun h => (zero t h).elim,fun h => (zx t h).elim⟩
  obtain ⟨_,_,g,hn⟩ := (contact_reach sym ee run (frame_direction.mp en)).resolve_left
    (fun zn => zero e ((pmx_row sym (pmx_of slide.toParallel) oe no (row zn) e).mp ee))
  refine ⟨_,_,g,?_⟩
  intro x y ex xy
  rcases contact_reach sym ee run (frame_direction.mp ex) with zx|⟨_,_,q,ax⟩
  · exact axis_sum_move sym (axis_sum_left o f o) (row zx) (row ((sc_origin g xy).mp zx)) am_refl
  obtain ⟨b,nb⟩ := q.1.1 n
  obtain ⟨z,oz⟩ := q.1.1 o
  have xb := axis_sum_pair sym zero q (show AxisSum Q f o e n o from ⟨_,slide,oe,no⟩) ax nb oz
  exact axis_sum_move sym xb am_refl (comm g q hn nb ax xy)
    (am_rev (row ((sc_origin q oz).mp zero)))

theorem diag_join (single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v)
    (ab : AxisSum Q f o a b c) (bx : AxisSum Q f o b x y) (ay : AxisSum Q f o a y z) :
    AxisSum Q f o c x z := by
  obtain ⟨_,m,ma,bc⟩ := ab
  obtain ⟨_,n,nb,xy⟩ := bx
  obtain ⟨u,yu⟩ := m.toParallel.total y
  have uz := single ⟨_,m,ma,yu⟩ ay
  exact ⟨_,axis_slide_chain n (axis_slide_sat m),⟨b,nb,c,bc,am_refl⟩,y,xy,u,yu,uz⟩

/-- Axis addition is commutative before any turn off the diagonal
    has been constructed. Negation preserves sums and gives inverses. -/
theorem diag_add (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (comm : hs_pair_order Q)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) (ab : AxisSum Q f o a b c) :
    AxisSum Q f o b a c := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have run := echo_run sym p ee fe
  have quiet := (spin_quiet sym).mpr fe
  have oe := step_unit ee zero sym slide.toParallel.total quiet
  have single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v :=
    fun {_ _ _ _} => diag_single r zero ee fe eq
  have ec : Contact.A Q e c := by
    obtain ⟨_,m,_,bc⟩ := ab
    have axis (i : X) := cancel_axis (x:=i) sym ee run slide.toParallel.total (lift_two_axes eq) quiet
    exact (axis c).mp (fun t ft h => (axis b).mpr eb t ft ((m.along bc t ft).mpr h))
  obtain ⟨_,_,g,neg⟩ := diag_negate r zero ee fe eq slide comm
  obtain ⟨x,ax⟩ := g.1.1 a
  obtain ⟨y,by'⟩ := g.1.1 b
  obtain ⟨z,cz⟩ := g.1.1 c
  have xy := axis_sum_pair sym zero g ab ax by' cz
  obtain ⟨u,au⟩ := axis_sum_total sym ee zero run slide oe (frame_direction.mp ea) z
  have oy := diag_join single (neg _ _ ea ax) xy au
  have uy := single oy (axis_sum_left o f y)
  obtain ⟨d,ba⟩ := axis_sum_total sym ee zero run slide oe (frame_direction.mp eb) a
  have dz := diag_join single ba (axis_sum_move sym au am_refl am_refl uy) (neg _ _ eb by')
  obtain ⟨_,m,ma,xo⟩ := dz
  obtain ⟨_,n,nb,yo⟩ := neg _ _ ec cz
  obtain ⟨v,va⟩ := n.toParallel.onto d
  have ov := single (x:=d) ⟨_,axis_slide_back m,xo,ma⟩ ⟨_,axis_slide_back n,yo,va⟩
  exact axis_sum_move sym ba am_refl am_refl (pmx_row sym (pmx_of n.toParallel) va nb (am_rev ov))

end

/-! ## RHDiagRight -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b i j k l m p r s t u v w x y z : X}
variable {g h : X}
variable {A T H G : X → X → Prop}

/-- On the opposite side, moving f along the first axis adds one
    to the reading at every t contacting f. Normalize the testing
    point and conjugate the addition by the partner change. -/
theorem diag_right (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (comm : hs_pair_order Q)
    (whole : WholeReading Q e) (tf : Q t f) (pf : Q p f)
    (ea : Contact.A Q e a) (ap : AxisSum Q f o a f p)
    (wz : LocalStep Q e f w z) (m : RawRead Q e t a w) : Contact.Match Q t p e z := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have run := echo_run sym norm ee fe
  have oe := step_unit ee zero sym slide.toParallel.total ((spin_quiet sym).mpr fe)
  rcases probe e t with ⟨l,el,tl⟩|miss
  · obtain ⟨_,_,pair,h⟩ := echo_move sym norm ee el (sym _ _ tl)
    have g := rb_shift_back (sc_swap sym pair)
    obtain ⟨s,ts⟩ := g.1.1 t
    have se := (g.2.2 ts h).mp tl
    obtain ⟨i,iw⟩ := g.2.1.2.1 w
    obtain ⟨j,je⟩ := g.2.1.2.1 e
    obtain ⟨k,kz⟩ := g.2.1.2.1 z
    have si := early_pair_first sym ee run comm g ts iw m
    have ia := raw_unique sym ee run si
      (raw_of_match sym ee run ea (early_unit_match sym ee whole se ea))
    have sj := early_pair_first sym ee run comm g ts je ((raw_contact sym ee whole t f).mp tf)
    have fj := (diag_read sym norm ee whole se sj.1).mp sj.2.1
    have we := diag_add r zero ee fe eq slide comm (.inl (fun _ => Iff.rfl)) m.1
      (show AxisSum Q f o e w z from ⟨_,slide,oe,wz⟩)
    have ik := axis_sum_pair sym zero (rb_shift_back (sc_swap sym g)) we iw je kz
    have ak := axis_sum_move sym ik ia am_refl am_refl
    obtain ⟨T,u,oa,fp⟩ := ap
    obtain ⟨b,jb⟩ := u.toParallel.total j
    have bk := diag_single r zero ee fe eq (show AxisSum Q f o a j b from ⟨T,u,oa,jb⟩) ak
    have pb := (frame_directional sym).mpr
      ((u.toParallel.compare (fun z => z e se) fp jb).mp ((frame_directional sym).mp fj))
    have ez := diag_axis r ee fe (lift_two_axes eq) m.1 wz
    have ek := frame_direction.mpr ((g.2.1.2.2 kz e).mpr (frame_direction.mp ez))
    have sk := (diag_read sym norm ee whole se ek).mpr
      (show Contact.Agree Q s p k from fun t st => (pb t st).trans (bk t))
    exact (early_pair_first sym ee run comm (rb_shift_back g) ts kz
      (raw_of_match sym ee run ek sk)).2.1
  have ft := echo_silent r zero ee ff fe probe (lift_two_axes eq) miss
  have mo : Contact.Match Q t a e o := by
    intro H G pair i j ti _
    exact ⟨fun h => (echo_quiet sym norm ee fe ea ((pair.1.2.2 ti f).mp ft) (sym _ _ h)).elim,
      fun h => (zero j (sym _ _ h)).elim⟩
  have wo := raw_unique sym ee run m (raw_of_match sym ee run
    (.inr (fun ⟨b,_,ob⟩ => zero b ob)) mo)
  have ze := echo_unique r (lift_two_axes eq) (step_input (fun t _ => wo t) (fun t _ => wo t) wz) oe
  have rt := ge_touch (frame_direction.mp ft) ff tf
  have tp := (rt p).mp (sym _ _ pf)
  exact fun _ _ h _ _ l i => (echo_hits sym norm tp ee _ _ h _ _ l i).trans (rw_column sym ze).symm

end

/-! ## RHDiagNormalized -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k p q r s t u v w x y z : X}
variable {A : X → X → Prop}

/-- Every normalized perpendicular pair passes the entire
    comparison. Transpose the unit comparison to tie the two
    offsets together, then add one in the two opposite slots. -/
theorem diag_normalized (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (comm : hs_pair_order Q)
    (de : Q d e) (df : Q d f)
    (fj : Contact.A Q f j) (jj : Q j j) (ej : PathTurn Q f e e j)
    (pf : Q p f) (qe : Q q e) (pq : ∀ t, Contact.A Q p t → ¬ Q q t) :
    PathTurn Q f e p q := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have axis := normalize_axis sym norm ee
  have whole := diag_whole r zero ee fe probe
  obtain ⟨a,ea,pa,ap⟩ := diag_translate r zero ee ff fe eq slide pf
  obtain ⟨b,fb,qb⟩ := echo_self sym norm zero ff (probe f q)
  have bq := diag_unit r zero ee fe de df fb qe qb
  have je := (incidence_match sym ee axis).mpr (ej.2 p q pf qe pq)
  have bj : Contact.Match Q b j e a := by
    have jq := (spin_agree sym (diag_reach sym norm jj)).mpr
      (show Contact.Agree Q j b q from fun i ji =>
        (qb i ((echo_line sym norm ff fj jj i).mpr ji)).symm)
    exact raw_chain (raw_transpose sym (raw_chain jq je))
      ((spin_agree sym (diag_reach sym norm ee)).mpr pa)
  refine ⟨pq,?_⟩
  intro t s tf se ts
  have js := (incidence_match sym ee axis).mpr (ej.2 t s tf se ts)
  have bs := diag_axial r ee ff comm fj jj ea fb bj js
  obtain ⟨w,read⟩ := ((raw_whole sym ee).mp whole).2 b s
  obtain ⟨z,wz⟩ := slide.toParallel.total w
  have left := diag_left r zero ee ff fe probe eq de df whole se bq wz read
  have ta := raw_of_match sym ee (echo_run sym norm ee fe) read.1
    (raw_chain (raw_flip bs) read.2.1)
  have right := diag_right r zero ee ff fe probe eq slide comm whole tf pf ea ap wz ta
  exact (incidence_match sym ee axis).mp (raw_chain left (raw_flip right))

end

/-! ## RHDiagTurn -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k n p q r t u v x y : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- Transfers off both marks now use commutation proved separately.
    The case split is on the second reading. At a blank the
    comparison holds directly. -/
theorem diag_turn (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (comm : hs_pair_order Q)
    (de : Q d e) (df : Q d f)
    (ce : Q c e) (dc : ∀ t, Contact.A Q d t → ¬ Q c t)
    (x : X) : ∃ v, PathTurn Q f e x v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v :=
    fun {_ _ _ _} => diag_single r zero ee fe eq
  obtain ⟨j,fj,jj,_,ej⟩ := diag_first r zero ee ff fe probe eq slide single comm de df ce dc
  rcases probe f x with ⟨t,ft,xt⟩|miss
  · obtain ⟨_,_,g,h⟩ := echo_move sym norm ff ft (sym _ _ xt)
    obtain ⟨p,px⟩ := g.2.1.2.1 x
    have pf := ((sc_swap sym g).2.2 px h).mpr xt
    obtain ⟨q,qe,pq⟩ := diag_pencil r zero ee ff fe probe join eq slide pf
    have turn := diag_normalized r zero ee ff fe probe eq slide comm de df fj jj ej pf qe pq
    obtain ⟨v,vq⟩ := g.1.2.1 q
    exact ⟨v,diag_extend r ee comm (sc_swap sym g) px vq turn⟩
  have ex := (spin_axis sym ee (echo_run sym norm ee fe) eq
    ((spin_quiet sym).mpr fe)).mp ((spin_quiet sym).mpr miss)
  rcases diag_reach sym norm ee x ex with blank|⟨_,_,g,h⟩
  · exact ⟨x,(incidence_turn sym ee (normalize_axis sym norm ee)).mp (blank_self sym blank)⟩
  obtain ⟨v,vj⟩ := g.2.1.2.1 j
  exact ⟨v,diag_extend r ee comm g h vj ej⟩

/-- A single direction suffices for the old turn tests. -/
theorem diag_line (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (test : ∀ k x a u v, Q k e → (k = d ∨ Contact.A Q f x) → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (turn : ∀ x, Contact.A Q d x → ∃ v, PathTurn Q f e x v) :
    hs_pair_order Q ∧ ∀ x, ∃ v, PathTurn Q f e x v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨c,dc⟩ := turn d (.inl (fun _ => Iff.rfl))
  have ce := ((incidence_match sym ee (normalize_axis sym norm ee)).mpr
    (dc.2 f e ff ee fe) Eq Eq (repeat_paired.mpr (sc_refl Q)) c f rfl rfl).mpr (sym _ _ df)
  have eq := diag_reflect r zero ee ff fe probe join both de df test ce dc.1
  obtain ⟨n,en,no⟩ := diag_predecessor r zero ee ff fe probe de df ce dc.1
  have slide := diag_slide r zero ee fe eq en no
  have comm : hs_pair_order Q := diag_order r zero ee ff fe probe join eq de df
    (fun _ => diag_pencil r zero ee ff fe probe join eq slide) turn
  exact ⟨comm,diag_turn r zero ee ff fe probe join eq slide comm de df ce dc.1⟩

end

/-! ## RHDiagInputs -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k n r t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Recover both tests and their common marks without importing the
    solution. Swapping the two point paths is the only product test. -/
theorem diag_inputs (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f o d c, Q f f ∧ (∀ t, ¬ Q o t) ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    Q d e ∧ Q d f ∧ Q c e ∧ (∀ t, Contact.A Q d t → ¬ Q c t) ∧
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨r,ee,probe,join,cycle,f,o,d,c,ff,zero,fe,both,de,df,ce,dc,unit,assoc⟩ := h
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have test := diag_tests r zero ee ff fe probe join both de df unit assoc
  have eq := diag_reflect r zero ee ff fe probe join both de df test ce dc
  obtain ⟨n,en,no⟩ := diag_predecessor r zero ee ff fe probe de df ce dc
  have slide := diag_slide r zero ee fe eq en no
  have comm : hs_pair_order Q := (diag_products r ee).mpr cycle
  refine ⟨sym,ee,norm,f,ff,?_,diag_agreement r zero ee ff fe probe join both de df test⟩
  intro x
  obtain ⟨u,xu⟩ := slide.toParallel.total x
  obtain ⟨v,xv⟩ := diag_turn r zero ee ff fe probe join eq slide comm de df ce dc x
  exact ⟨u,v,xu,xv⟩

end

/-! ## RHCornerInputs -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k r t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Without choosing a blank, a diagonal, a perpendicular or a
    motion, the static tests give two explicit alternatives. -/
theorem corner_cases (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, Q f f ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    ((∀ x y, Q x y → Q x x) ∧
      ∃ f o d, Q f f ∧ (∀ t, ¬ Q o t) ∧ ¬ Q e f ∧ Q d e ∧ Q d f ∧
      (∀ x, Contact.Row Q x o ∨ Contact.Row Q x e ∨ Contact.Row Q x f ∨ Contact.Row Q x d) ∧
      (∀ x y, Q x y ↔ (Q x e ∧ Q y e) ∨ (Q x f ∧ Q y f))) ∨
    ((∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f o d c, Q f f ∧ (∀ t, ¬ Q o t) ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    Q d e ∧ Q d f ∧ Q c e ∧ (∀ t, Contact.A Q d t → ¬ Q c t) ∧
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) := by
  obtain ⟨r,ee,project,join,cycle,f,ff,fe,both,laws⟩ := h
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨⟨o,zero⟩,probe⟩ := corner_search sym norm ee fe project
  obtain ⟨d,de,df⟩ := corner_joint sym norm ee ff fe join
  obtain ⟨unit,assoc⟩ := laws d de df
  rcases corner_alternative r zero ee ff fe probe join both de df assoc with
    ⟨loops,rows,table⟩|⟨_,c,ce,dc⟩
  · exact .inl ⟨loops,f,o,d,ff,zero,fe f (.inl (fun _ => Iff.rfl)),de,df,rows,table⟩
  exact .inr ⟨r,ee,probe,join,cycle,f,o,d,c,ff,zero,fe,both,de,df,ce,dc,unit,assoc⟩

/-- It suffices to exclude universal self-contact on live rows.
    No witness of that failure is supplied. -/
theorem corner_inputs (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (¬ ∀ x y, Q x y → Q x x) ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, Q f f ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨r,ee,miss,tests⟩ := h
  exact diag_inputs ((corner_cases ⟨r,ee,tests⟩).resolve_left (fun bad => miss bad.1))

end

/-! ## RHExactColumn -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b c i j k l m p s t u v w x y z : X}
variable {g h : X}
variable {A B H G : X → X → Prop}

/-- A single column suffices. Only the entries in the direction
    of a known contact are compared, and only positive tests are
    used. There is no unit, slide, or second mark. -/
theorem exact_column (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (pair : sc_pair Q H G) (other : sc_pair Q A B)
    (kt : Q k t)
    (keep : ∀ x u, Contact.A Q k x → H x u → Contact.Match Q x t u s)
    (xi : H x i) (ij : A i j) (xl : A x l) (lm : H l m) :
    Contact.Row Q j m := by
  obtain ⟨y,yk⟩ := other.1.2.1 k
  obtain ⟨u,yu⟩ := pair.1.1 y
  obtain ⟨w,uw⟩ := other.1.1 u
  obtain ⟨v,kv⟩ := pair.1.1 k
  have ky := frame_direction.mpr ((other.1.2.2 yk k).mpr am_unit)
  have ws := (keep y u ky yu A B (repeat_paired.mpr other) k w yk uw).mp kt
  have vs := (keep k v (.inl am_refl) kv Eq Eq (repeat_paired.mpr (sc_refl Q)) k v rfl rfl).mp kt
  exact diag_pin sym p (sc_join pair other) (sc_join other pair)
    ⟨u,yu,uw⟩ ⟨k,yk,kv⟩ ws vs ⟨i,xi,ij⟩ ⟨l,xl,lm⟩

/-- Convert the point tests to the column needed above. -/
theorem exact_commute (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (aj : Q a j) (change : ExactChange Q a v) (other : sc_pair Q A B)
    (xi : ContactPath Q a v x i) (iu : A i u) (xl : A x l) (lm : ContactPath Q a v l m) :
    Contact.Row Q u m := by
  obtain ⟨s,_,read⟩ := change.2 j
  have pair := echo_pair sym p aj (exact_shared change)
  refine exact_column sym p (repeat_paired.mp pair) other aj (s:=s) ?_ xi iu xl lm
  intro b c _ bc H G test h g bh cg
  obtain ⟨z,az⟩ := test.1.1 a
  have id := exact_identity change
  exact read b c bc z h g (incidence_lift test az az (id a))
    (incidence_lift test az bh (id b)) (incidence_lift test az cg (id c))

/-- Every live first input of the direction reaches the representative
    in two steps of the very same exact comparison. -/
theorem exact_twice (sym : ∀ x y, Q x y → Q y x)
    (h : ReturnedCell Q k x v) (vs : Q v s) (ky : Contact.A Q k y) (yt : Q y t) :
    ∃ a j, Q a j ∧ ExactChange Q a v ∧ ContactPath Q a v y a ∧ ContactPath Q a v a v := by
  obtain ⟨a,av,ya,change⟩ := (h.2.2.resolve_left (fun z => z s vs)) y t ky yt
  have step := normalize_second sym (exact_shared change) ya av yt
  rcases ya.2 with ⟨z,_⟩|⟨_,_,⟨_,j,_,aj,_⟩,_⟩
  · exact (z t yt).elim
  exact ⟨a,j,aj,change,ya,step⟩

end

/-! ## RHExactOrder -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b c d i j k l m n p q r s t u v w x y z : X}
variable {g h : X}
variable {A B H G : X → X → Prop}

/-- The output is on the reading direction. Membership was not
    requested of the representative. -/
theorem exact_axis (sym : ∀ x y, Q x y → Q y x)
    (kt : Q k t) (h : ReturnedCell Q k x v) : Contact.A Q k v := by
  rcases h.2.2 with blank|run
  · exact .inr (fun ⟨i,_,vi⟩ => blank i vi)
  obtain ⟨a,av,ka,change⟩ := run k t (.inl am_refl) kt
  have step := normalize_second sym (exact_shared change) ka av kt
  exact (step.1 k).mp ((ka.1 k).mp (.inl am_refl))

/-- At any one returned contact a given paired change agrees
    everywhere with the square of an exact change. Move the second
    comparison through each factor. -/
theorem exact_square (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (kt : Q k t) (h : ReturnedCell Q k t v)
    (pair : sc_pair Q H G) (other : sc_pair Q A B)
    (xi : H x i) (ij : A i j) (xl : A x l) (lm : H l m) :
    Contact.Row Q j m := by
  have vk := h.2.1.mp kt
  obtain ⟨y,yv⟩ := pair.1.2.1 v
  obtain ⟨s,sk⟩ := pair.2.1.2.1 k
  have ky := frame_direction.mpr ((pair.1.2.2 yv k).mpr (frame_direction.mp (exact_axis sym kt h)))
  obtain ⟨a,b,ab,g,ya,av⟩ := exact_twice sym h vk ky ((pair.2.2 yv sk).mpr vk)
  have q := repeat_paired.mp (echo_pair sym p ab (exact_shared g))
  have sq {z r c d : X} (zr : H z r) (zc : ContactPath Q a v z c) (cd : ContactPath Q a v c d) :=
    diag_pin sym p pair (sc_join q q) yv ⟨a,ya,av⟩ vk vk zr ⟨c,zc,cd⟩
  obtain ⟨c,xc⟩ := g.1 x
  obtain ⟨d,cd⟩ := g.1 c
  obtain ⟨u,du⟩ := other.1.1 d
  obtain ⟨w,cw⟩ := other.1.1 c
  obtain ⟨n,ln⟩ := g.1 l
  obtain ⟨z,nz⟩ := g.1 n
  obtain ⟨r,wr⟩ := g.1 w
  have ju := rw_pair_congr other ij du (sq xi xc cd)
  have ur := exact_commute sym p ab g other cd du cw wr
  have wn := exact_commute sym p ab g other xc cw xl ln
  exact am_trans ju (am_trans ur (am_trans (rw_pair_congr q wr nz wn) (am_rev (sq lm ln nz))))

/-- No contact is specified in advance. A positive test on either
    side supplies the contact used to prove its own return. -/
theorem exact_order (r : ∀ k x, Q k x → ∃ v, ReturnedCell Q k x v) : hs_pair_order Q := by
  obtain ⟨sym,p⟩ := echo_contact.mpr (exact_echo r)
  intro H G A B x i j l m pair other xi ij xl lm
  have go (k t : X) (kt : Q k t) : Contact.Row Q j m := by
    obtain ⟨v,h⟩ := r k t kt
    exact exact_square sym p kt h pair other xi ij xl lm
  exact fun t => ⟨fun jt => (go j t jt t).mp jt,fun mt => (go m t mt t).mpr mt⟩

end

/-! ## RHExactReturn -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b c i j k l m p q r s t u v x y z : X}
variable {h : X}
variable {A H G : X → X → Prop}

/-- The exchange law upgrades the return of shared contacts to
    equality of all comparisons on every column. -/
theorem exact_upgrade (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (comm : hs_pair_order Q) (aj : Q a j) (shared : KeepsShared Q a v) :
    ExactChange Q a v := by
  have q := repeat_paired.mp (echo_pair sym p aj shared)
  have cover := echo_cover sym p aj
  have extend (b : X) (ab : ContactPath Q a b a b) : ∃ c, PathReturn Q a b c := by
    have hit : ∃ i, Q b i := by
      rcases ab.2 with ⟨z,_⟩|⟨_,_,⟨_,_,s,_,_,_,bs,_⟩,_⟩
      · exact (z j aj).elim
      exact ⟨s,bs⟩
    obtain ⟨i,bi⟩ := hit
    obtain ⟨_,_,pair,h⟩ := echo_move sym p aj ((ab.1 a).mp (.inl am_refl)) bi
    obtain ⟨c,ac⟩ := pair.2.1.1 a
    exact ⟨c,incidence_return.mpr (incidence_pair sym cover (repeat_paired.mpr pair) h ac)⟩
  refine ⟨shared.1,?_⟩
  intro t
  obtain ⟨s,ts⟩ := q.2.1.1 t
  refine ⟨s,fun k => ((repeat_paired.mpr q).2.1.2.2 ts k).mp,?_⟩
  intro x u xu
  apply (incidence_compare cover extend).mp
  intro H G test i l xi ul
  obtain ⟨m,im⟩ := shared.1 i
  have lm := comm q (repeat_paired.mp test) xu ul xi im
  exact (q.2.2 im ts).trans (lm s).symm

/-- Every representative on a live direction is reachable, even
    for a cell whose value is not a contact. -/
theorem exact_restore (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (comm : hs_pair_order Q) (kt : Q k t)
    (kv : Contact.A Q k v) (read : Contact.Agree Q k x v) : ReturnedCell Q k x v := by
  have hit : Q k x ↔ Q v k := (Iff.intro (sym k x) (sym x k)).trans (read k (.inl am_refl))
  refine ⟨read,hit,?_⟩
  rcases echo_cases sym p kt v with blank|⟨s,vs⟩
  · exact .inl blank
  right
  intro y i ky yi
  obtain ⟨a,shared,ya,av⟩ := echo_path sym p vs ((echo_line sym p kt kv vs y).mp ky) yi
  have live : ∃ j, Q a j := by
    rcases ya.2 with ⟨z,_⟩|⟨_,_,⟨_,j,_,aj,_⟩,_⟩
    · exact (z i yi).elim
    exact ⟨j,aj⟩
  obtain ⟨j,aj⟩ := live
  exact ⟨a,(av.1 a).mp (.inl am_refl),ya,exact_upgrade sym p comm aj shared⟩

/-- Exact return of positive entries alone is precisely the old
    contact equation together with exchange, including empty tables. -/
theorem exact_positive :
    (∀ k x, Q k x → ∃ v, ReturnedCell Q k x v) ↔
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ hs_pair_order Q := by
  refine ⟨fun r => ⟨exact_echo r,exact_order r⟩,?_⟩
  rintro ⟨r,comm⟩ k x kx
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨v,_,kv,read,_⟩ := echo_row sym p kx
  exact ⟨v,exact_restore sym p comm kx kv ((read x).mp kx)⟩

/-- A live row suffices to extract projection also at blank
    references. A blank sees every point in its direction. -/
theorem exact_cells (ij : Q i j) :
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ↔
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ hs_pair_order Q ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) := by
  constructor
  · intro h
    obtain ⟨r,comm⟩ := exact_positive.mp (fun k x kx => h k x x kx)
    obtain ⟨sym,p⟩ := echo_contact.mpr r
    refine ⟨r,comm,?_⟩
    intro k x
    rcases echo_cases sym p ij k with z|⟨t,kt⟩
    · exact ⟨x,.inr (fun ⟨t,kt,_⟩ => z t kt),fun _ _ => Iff.rfl⟩
    obtain ⟨v,back⟩ := h k t x kt
    exact ⟨v,exact_axis sym kt back,back.1⟩
  rintro ⟨r,comm,project⟩ k t x kt
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨v,kv,read⟩ := project k x
  exact ⟨v,exact_restore sym p comm kt kv read⟩

end

/-! ## RHExactGeometry -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k l p r s t v x y : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Before choosing any unit or using a reading composition law,
    the two unmarked consistency checks on a nonconstant relation
    supply the perpendicular and incidence results at every live row. -/
theorem exact_geometry (ij : Q i j) (h : (∃ x y, ¬ Q x y) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ hs_pair_order Q ∧ (∃ o, Origin Q o) ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ e t, Q e t → ∃ f s, Q f s ∧ ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    (∀ e t f, Q e t → ¬ Contact.A Q e f →
      ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    (∀ e d f, Q e e → Q d e → Q d f → ¬ Q e f → ¬ Q d d) := by
  obtain ⟨⟨x,y,miss⟩,read,equalize⟩ := h
  obtain ⟨r,comm,project⟩ := (exact_cells ij).mp read
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨o,zero⟩ := exact_blank sym p ij project equalize miss
  exact ⟨r,comm,⟨o,zero⟩,project,exact_join sym p equalize zero project,
    fun _ _ et => exact_polar sym p equalize zero et,
    fun _ _ _ et off _ _ ex fy => exact_two sym p equalize et off ex fy,
    fun _ _ _ => exact_exception sym p equalize⟩

end

/-! ## RHNormalizeSquare -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {A B H G : X → X → Prop}

/-- In a solution, any live reference covers all names in two
    shared contacts. Moving the reference needs no extra input. -/
theorem normalize_routes (w : rw_marked Q e o f M D P) (cells : DirectionTests Q e)
    (na : ¬ Origin Q a) (x : X) : ContactPath Q a a x x := by
  refine ⟨fun _ => Iff.rfl,?_⟩
  rcases ag_classify w x with z|⟨t,xt⟩
  · exact .inl ⟨z,z⟩
  have p := repeat_paired.mpr (sc_refl Q)
  rcases self_dichotomy w a x with ax|⟨s,as',xs⟩
  · obtain ⟨_,_,r,h⟩ := rsl_orbit w na (fun z => z t xt) (frame_direction.mp ax)
    obtain ⟨l,nl,_,quiet⟩ := af_partner w na
    have off : ¬ Contact.A Q a l := by
      intro al
      obtain ⟨_,_,rel,g⟩ := rsl_orbit w na nl (frame_direction.mp al)
      have miss := (spin_quiet w.1).mp (oc_quiet w.1 (rb_shift_back rel) g quiet)
      obtain ⟨d,ad⟩ := (ag_classify w a).resolve_left na
      obtain ⟨j,aj,same⟩ := self_project cells a d
      exact miss j aj (w.1 _ _ ((same a (.inl (fun _ => Iff.rfl))).mp (w.1 _ _ ad)))
    have left := (self_dichotomy w a l).resolve_left off
    have right := (self_dichotomy w l x).resolve_left (fun lx =>
      off (local_incidence (((repeat_paired.mpr r).1.2.2 h l).mpr lx)))
    exact .inr ⟨l,l,incidence_share p rfl rfl left,incidence_share p rfl rfl right⟩
  exact .inr ⟨a,a,incidence_share p rfl rfl ⟨s,as',as'⟩,incidence_share p rfl rfl ⟨s,as',xs⟩⟩

/-- Lift a paired change to a repeated path. Only the two-step
    test at e is used, even when x and v lie on another direction. -/
theorem normalize_square (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (routes : ∀ a, ¬ Origin Q a → ∀ t, ContactPath Q a a t t) (nx : ¬ Origin Q x)
    (p : Contact.Paired Q H G) (xv : H x v) :
    ∃ a, Contact.A Q a v ∧ KeepsShared Q a v ∧ ContactPath Q a v x a := by
  obtain ⟨b,eb⟩ := p.1.1 e
  have along := (p.1.2.2 eb e).mp (.inl (fun _ => Iff.rfl))
  have live : ¬ Origin Q b := fun z =>
    (sc_origin (repeat_paired.mp p) eb).mpr z e loop
  obtain ⟨A,B,i,r,ei,ib⟩ := ((incidence_roots axis b).mp along).resolve_left live
  obtain ⟨a,xa⟩ := r.1.1 x
  obtain ⟨u,au⟩ := r.1.1 a
  have cover := incidence_routes loop axis
  have square := repeat_paired.mpr (sc_join (repeat_paired.mp r) (repeat_paired.mp r))
  have uv := incidence_unique sym square (show ∃ j, A e j ∧ A j b from ⟨i,ei,ib⟩)
    (show ∃ j, A x j ∧ A j u from ⟨a,xa,au⟩) (incidence_lift p eb xv (cover x))
  have s := repeat_paired.mp r
  obtain ⟨_,g,sat⟩ := ge_saturate s
  have av := sat _ _ _ au uv
  have xa' := sat _ _ _ xa (fun _ => Iff.rfl)
  have q := repeat_paired.mpr g
  obtain ⟨j,aj⟩ := q.2.1.1 a
  have ca := routes a (fun z => nx ((sc_origin g xa').mpr z))
  have paired := incidence_return.mpr (incidence_pair sym ca q av aj)
  exact ⟨a,(q.1.2.2 av a).mp (.inl (fun _ => Iff.rfl)),shared_forget ⟨paired.1,fun l m n k h j' =>
    (paired.2.2 l m n k h j').mp⟩,incidence_lift q av xa' (ca x)⟩

/-- The normalized solution supplies the rule on every live
    direction. Project a contact of k, then transport x to it. -/
theorem normalize_necessary (s : rax_solution Q e K L) (loop : Q e e) :
    Normalizes Q := by
  have cells := contact_direction_iff.mpr ⟨loop,K,L,s⟩
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  rintro k x kx ⟨t,kt⟩ ⟨u,xu⟩
  have nk : ¬ Origin Q k := fun z => z t kt
  have nx : ¬ Origin Q x := fun z => z u xu
  obtain ⟨v,kv,same⟩ := self_project cells k t
  have hit := (same k (.inl (fun _ => Iff.rfl))).mp (w.1 _ _ kt)
  obtain ⟨H,_,p,xk⟩ := rsl_orbit w nx nk (frame_direction.mp (local_incidence kx))
  obtain ⟨A,_,q,move⟩ := rsl_orbit w nk (fun z => z k hit) (frame_direction.mp kv)
  obtain ⟨a,av,h,xa⟩ := normalize_square w.1 loop (fun i => (incidence_axis s loop i).mp)
    (fun _ => normalize_routes w cells) nx
    (repeat_paired.mpr (sc_join p q)) (show ∃ j, H x j ∧ A j v from ⟨k,xk,move⟩)
  exact ⟨a,v,av,w.1 _ _ hit,h,xa⟩

end

/-! ## RHProbeRows -/
section
variable {X : Type} {Q : X → X → Prop}
variable {f a b i j k l p r s t u v w x y : X}
variable {A : X → X → Prop}

/-- Within a single direction, equality of rows is stable under
    double negation. The live case has an actual positive witness. -/
theorem probe_stable (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (tb : Q t b) (tu : Contact.A Q t u) (tv : Contact.A Q t v)
    (nn : ¬ ¬ Contact.Row Q u v) : Contact.Row Q u v := by
  rcases echo_cases sym p tb u with blank|⟨s,us⟩
  · exact fun a => ⟨fun ua => (blank a ua).elim,
      fun va => (nn (fun row => blank a ((row a).mpr va))).elim⟩
  rcases (echo_line sym p tb tu us v).mp tv with row|no
  · exact am_rev row
  exact (nn (fun row => no ⟨s,us,(row s).mp us⟩)).elim

/-- Agreement on references meeting k suffices on its silent rows.
    For a silent test t, compare both returns along t at a joint
    reference. Only double negation of a joint reference is used. -/
theorem probe_row (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ks : Q k s) (cells : ∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v)
    (test : ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j)
    (qi : ∀ b, Contact.A Q k b → ¬ Q i b) (qj : ∀ b, Contact.A Q k b → ¬ Q j b)
    (first : ∀ r, Q r k → Contact.Agree Q r i j) : Contact.Row Q i j := by
  intro t
  obtain ⟨a,ha⟩ := cells k s t ks
  rcases echo_cases sym p ks a with empty|⟨b,ab⟩
  · have quiet (l : X) (kl : Contact.A Q k l) (tl : Q t l) := empty l ((ha.1 l kl).mp tl)
    rcases echo_cases sym p ks t with blank|⟨b,tb⟩
    · exact ⟨fun it => (blank i (sym _ _ it)).elim,fun jt => (blank j (sym _ _ jt)).elim⟩
    obtain ⟨u,hi⟩ := cells t b i tb
    obtain ⟨v,hj⟩ := cells t b j tb
    have tu := exact_axis sym tb hi
    have tv := exact_axis sym tb hj
    have off := echo_off sym p tb quiet (.inl am_refl) (.inl am_refl) tb ks
    have row : Contact.Row Q u v := by
      apply probe_stable sym p tb tu tv
      intro no
      apply off
      right
      rintro ⟨l,tl,kl⟩
      have kl := sym _ _ kl
      apply no
      apply echo_separate sym p tl tu tv
      intro w lw
      exact (test t i u l quiet qi hi kl w lw).symm.trans
        ((first l kl w lw).trans (test t j v l quiet qj hj kl w lw))
    exact (hi.1 t (.inl am_refl)).trans ((row t).trans (hj.1 t (.inl am_refl)).symm)
  obtain ⟨l,al,dir,_⟩ := normalize_target sym p ab
  have kl := (dir k).mp (exact_axis sym ks ha)
  have tl := (ha.1 l kl).mpr al
  obtain ⟨_,_,pair,move⟩ := echo_move sym p ks kl (sym _ _ tl)
  obtain ⟨r,rt⟩ := pair.2.1.2.1 t
  have rk := ((sc_swap sym pair).2.2 rt move).mpr tl
  exact first r rk t (frame_direction.mpr ((pair.2.1.2.2 rt r).mp am_unit))

end

/-! ## RHProbeGeometry -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {o f a b i j k l p r s t v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Only existence of one common reading is used to find a blank. -/
theorem probe_blank (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ij : Q i j) (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (miss : ¬ Q x y) : ∃ o, Origin Q o := by
  rcases echo_cases sym p ij x with z|⟨t,xt⟩
  · exact ⟨x,z⟩
  obtain ⟨v,xv,dirs,_⟩ := normalize_target sym p xt
  obtain ⟨a,xa,ya⟩ := project x y
  have va := local_incidence ((dirs a).mp (local_incidence xa))
  have diff (row : Contact.Row Q v a) := miss (sym _ _ ((ya x (.inl am_refl)).mpr
    ((row x).mp (sym _ _ xv))))
  obtain ⟨k,s,ks,same⟩ := equalize v a
  obtain ⟨o,ko,vo⟩ := project k v
  refine ⟨o,?_⟩
  intro b ob
  obtain ⟨l,ol,dir,_⟩ := normalize_target sym p ob
  have kl := (dir k).mp ko
  have vl := (vo l kl).mpr ol
  exact diff (ge_touch (frame_direction.mp va) vl ((same l kl).mp vl))

/-- A silent return along any live silent direction preserves
    the whole row. All silent points lie on that direction. -/
theorem probe_line (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ks : Q k s) (cells : ∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v)
    (test : ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j)
    (ft : Q f t) (quiet : ∀ b, Contact.A Q k b → ¬ Q f b) :
    ∀ x, Contact.A Q f x ↔ ∀ b, Contact.A Q k b → ¬ Q x b := by
  intro x
  constructor
  · exact fun fx b kb => echo_quiet sym p ft quiet fx kb
  intro miss
  obtain ⟨v,h⟩ := cells f t x ft
  have fv := exact_axis sym ft h
  have row := probe_row sym p ks cells test miss (fun _ kb => echo_quiet sym p ft quiet fv kb)
    (fun r => test f x v r quiet miss h)
  exact frame_direction.mpr (am_along (frame_direction.mp fv) (am_rev row))

end

/-! ## RHSampleUnit -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e a b i j k l m p r s t u v w x y z : X}
variable {g h : X}
variable {A B H G : X → X → Prop}

/-- One positive test suffices for exchange. When one order ends
    at e, require only that the other contacts e. Lift preimages
    of e and propagate that single contact through the table. -/
theorem sample_order (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ee : Q e e) :
    hs_pair_order Q ↔ ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e := by
  have axis := normalize_axis sym p ee
  constructor
  · intro comm a b x u w z ea eb xu ue xw wz
    obtain ⟨_,g⟩ := incidence_extend sym ee axis ea
    obtain ⟨_,h⟩ := incidence_extend sym ee axis eb
    have same := comm (repeat_paired.mp (incidence_return.mp g))
      (repeat_paired.mp (incidence_return.mp h)) xu ue xw wz
    exact (same e).mp ee
  intro check H G A B y i j l m pair other yi ij yl lm
  obtain ⟨a,ea⟩ := pair.1.1 e
  obtain ⟨b,eb⟩ := other.1.1 e
  obtain ⟨u,ue⟩ := other.1.2.1 e
  obtain ⟨x,xu⟩ := pair.1.2.1 u
  obtain ⟨w,xw⟩ := other.1.1 x
  obtain ⟨z,wz⟩ := pair.1.1 w
  have cover := echo_cover sym p ee
  have left := repeat_paired.mpr pair
  have right := repeat_paired.mpr other
  have ze := check a b x u w z (incidence_lift left ea ea (cover e))
    (incidence_lift right eb eb (cover e)) (incidence_lift left ea xu (cover x))
    (incidence_lift right eb ue (cover u)) (incidence_lift right eb xw (cover x))
    (incidence_lift left ea wz (cover w))
  exact diag_pin sym p (sc_join pair other) (sc_join other pair)
    ⟨u,xu,ue⟩ ⟨w,xw,wz⟩ ee ze ⟨i,yi,ij⟩ ⟨l,yl,lm⟩

/-- Recover all exact changes and returned representatives before
    using a common reading or the law of intersection readings. -/
theorem sample_return (ee : Q e e) (xi : Q x i) (miss : ¬ Q x x)
    (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k)
    (check : ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) :
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    ∀ a v j, Q a j → KeepsShared Q a v → ExactChange Q a v := by
  have sym := sample_symmetric read
  have p := sample_normal read gap xi miss
  have comm : hs_pair_order Q := (sample_order sym p ee).mpr check
  refine ⟨?_,fun _ _ _ aj => exact_upgrade sym p comm aj⟩
  intro k t y kt
  obtain ⟨v,kv,same,_⟩ := read k t y kt
  exact ⟨v,exact_restore sym p comm kt kv same⟩

/-- All three tests are necessary. In the disjoint case ask
    for the first step alone and forget the exact column. -/
theorem sample_needed (ee : Q e e) (cells : ∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) :
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) := by
  obtain ⟨r,comm,project⟩ := (exact_cells ee).mp cells
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  refine ⟨?_,?_,(sample_order sym p ee).mp comm⟩
  · intro k t x kt
    obtain ⟨v,kv,same⟩ := project k x
    exact ⟨v,kv,same,fun kx => (same k (.inl am_refl)).mp (sym _ _ kx)⟩
  intro k y t s kt ys off
  obtain ⟨a,h,ya,_⟩ := echo_path sym p kt (.inr off) ys
  exact ⟨a,ya,h⟩

end

/-! ## RHSharedVisible -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j p r s t u v x y z : X}
variable {g h : X}
variable {A H G : X → X → Prop}

/-- Only the second direction needs to be tested for visibility.
    The test uses neither a blank name nor arbitrary cell comparison. -/
theorem shared_access (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (see : ∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) :
    ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t := by
  intro t ft live miss
  apply live
  apply see t ft
  intro a i ea fi it
  obtain ⟨_,r⟩ := incidence_extend sym loop axis ea
  have p := repeat_paired.mp (incidence_return.mp r)
  obtain ⟨b,bt⟩ := p.2.1.2.1 t
  have bf := (p.2.1.2.2 bt f).mpr (frame_direction.mp ft)
  have fb := ge_touch bf ff (sym _ _ ((p.2.2 fi bt).mpr it))
  obtain ⟨g,fg⟩ := p.2.1.1 f
  obtain ⟨_,s,sat⟩ := ge_saturate (sc_swap sym p)
  exact miss ⟨_,_,s,sat _ _ _ fg (rw_pair_congr (sc_swap sym p) fg bt fb)⟩

/-- Projection of the perpendicular answer at the unit produces a
    blank. In its local diagram the first projection is blank by the
    unit comparison, the second by visibility at f alone. -/
theorem shared_middle (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (see : ∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ej : PathTurn Q f e e j) :
    ∃ w, Q w e ∧ sx_quiet Q f w := by
  obtain ⟨o,zero⟩ := incidence_blank loop axis total ej
  obtain ⟨_,d,_,df,_,a,b,w,_,ea,oa,fb,ab,we,bw,_⟩ := total o
  have za : Origin Q a := by
    rcases incidence_reach axis ea with z|⟨_,_,p,h⟩
    · exact z
    obtain ⟨v,ev⟩ := p.2.1.1 e
    have et := (p.2.1.2.2 ev e).mp (.inl (fun _ => Iff.rfl))
    exact (zero v ((oa v et).mpr ((p.2.2 h ev).mp loop))).elim
  have zb := blank_axis_zero sym (shared_access sym loop ff axis see) df fb
    ((spin_quiet sym).mpr (fun t dt bt => za t ((ab t dt).mpr bt)))
  exact ⟨w,we,(spin_quiet sym).mpr (fun t ft wt => zb t ((bw t ft).mpr wt))⟩

/-- The perpendicular output cannot be blank on a live input in
    the second direction. The unit column point law is unused. -/
theorem shared_reflect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (see : ∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ej : PathTurn Q f e e j)
    (fx : Contact.A Q f x) (xu : TestAt Q f e x u) (zu : Origin Q u) :
    Origin Q x := by
  obtain ⟨w,we,fw⟩ := shared_middle sym loop ff axis see total ej
  apply see x fx
  intro a i ea fi ix
  obtain ⟨_,r⟩ := incidence_extend sym loop axis ea
  obtain ⟨v,_,uv,_⟩ := r.1 u
  have test := xu.2 f w ff we fw _ _ (incidence_return.mp r) v i uv fi
  exact inward_blank uv zu w (test.mpr ix)

end

/-! ## RHSharedMotion -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a i j k t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Only point recognition at a contact with e is used. Test
    that implication at the blank to exclude a silent diagonal. -/
theorem shared_diagonal (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (point : ∀ k x, Q k e → (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) :
    ∀ k, Q k e → ¬ sx_quiet Q k k := by
  intro k ke quiet
  have same := (point k o ke).mpr ⟨.inr (fun ⟨i,_,oi⟩ => zero i oi),fun t kt =>
    ⟨fun hit => (zero t hit).elim,fun hit => ((spin_quiet sym).mp quiet t kt hit).elim⟩⟩
  exact zero e ((same e).mpr ke)

/-- Construct the global motion at the very same e and f. Its
    graph is exactly the local perpendicular test. Every output has
    a predecessor, and three applications give the inverse. -/
theorem shared_motion (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ∧
    (∀ k x, Q k e → (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    Q f f ∧
    (∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) :
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    (∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x) ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    ∃ o, Origin Q o ∧ LocalStep Q e f o e := by
  obtain ⟨sym,loop,reach,point,ff,see,each,forward⟩ := h
  have axis := (inward_axis sym loop).mp ((shared_axis sym loop).mp reach)
  have total (x : X) : ∃ u, LocalStep Q e f x u := by
    obtain ⟨u,_,xu,_⟩ := each x
    exact ⟨u,xu⟩
  have one (x : X) : ∃ u, TestAt Q f e x u := by
    obtain ⟨_,v,_,xv⟩ := each x
    exact ⟨v,(incidence_turn sym loop axis).mpr xv⟩
  obtain ⟨_,j,_,ej⟩ := each e
  obtain ⟨_,zero⟩ := incidence_blank loop axis total ej
  have back (x u : X) := shared_reflect (x:=x) (u:=u) sym loop ff axis see total ej
  have roots := incidence_roots axis
  obtain ⟨run,_⟩ := cancel_start sym loop ff roots total one back
  obtain ⟨fe,_,_,_,eq⟩ := cancel_recover sym loop ff total forward one back run zero
    (shared_diagonal sym zero point)
  have small := (blank_flow sym).mpr (cancel_global sym loop run zero ff fe one back eq)
  obtain ⟨rot,across⟩ := blank_motion sym loop ff roots eq small
  have turn (x y : X) : TestAt Q f e x y ↔ PathTurn Q f e x y :=
    incidence_turn sym loop axis
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,(turn _ _).mp across,?_,eq,spin_blank sym loop run eq fe⟩
  · exact fun x => (rot.1.left x).imp (fun _ => (turn _ _).mp)
  · exact fun y => (rot.1.right y).imp (fun _ => (turn _ _).mp)
  · intro x y u v xu yv
    exact rot.1.edge ((turn _ _).mpr xu) ((turn _ _).mpr yv)
  · exact fun x y xy => rot.2 x y ((turn _ _).mpr xy)
  intro x y
  refine (turn x y).symm.trans ((blank_inverse sym loop ff roots eq small x y).trans ?_)
  exact exists_congr fun z => exists_congr fun u =>
    and_congr (turn y z) (and_congr (turn z u) (turn u x))

end

/-! ## RHSharedCriterion -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o f a i j k s u v x y : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A : X → X → Prop}

/-- Recover all point recognition using the unit column, visibility
    in just the other direction and the two local output tests. -/
theorem shared_solve (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ∧
    (∀ k x, Q k e → (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    ∃ f, Q f f ∧
    (∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) :
    Q e e ∧ ∃ K L, rax_solution Q e K L := by
  obtain ⟨sym,loop,reach,point,f,ff,see,each,forward⟩ := h
  have axis := (inward_axis sym loop).mp ((shared_axis sym loop).mp reach)
  obtain ⟨rot,fe,_,eq,_,zero,_⟩ := shared_motion
    ⟨sym,loop,reach,point,ff,see,each,forward⟩
  exact contact_direction_iff.mp (lift_column
    ⟨sym,loop,incidence_roots axis,_,f,rot,fe,eq⟩
    (fun k ke h => shared_diagonal sym zero point k ke ((spin_quiet sym).mpr h)))

/-- Only one slot appears in the return test. There is no
    assumption of detection at every live direction. -/
theorem shared_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ∧
    (∀ k x, Q k e → (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    ∃ f, Q f f ∧
    (∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  refine ⟨?_,shared_solve⟩
  intro sol
  have point := (cancel_criterion.mp sol).1
  obtain ⟨sym,loop,reach,detect,f,ff,each,forward⟩ := inward_criterion.mp sol
  obtain ⟨_,K,L,s⟩ := sol
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have zero := ra_origin w
  refine ⟨sym,loop,(shared_axis sym loop).mpr reach,fun k x _ => point k x,
    f,ff,?_,each,forward⟩
  intro x fx miss
  apply detect f x f o ff fx zero
  intro a i j ea fi _
  exact ⟨fun hit => (miss a i ea fi hit).elim,fun hit => (zero j (sym _ _ hit)).elim⟩

end

/-! ## RHNormalizeCriterion -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f a i k p s u v x y : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A : X → X → Prop}

/-- Obtain the earlier point tests from one unmarked rule, before
    constructing the motion, either table or any coordinates. -/
theorem normalize_inputs (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ∧
    (∀ k x, Q k e → (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    ∃ f, Q f f ∧
    (∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨sym,ee,p,f,ff,each,forward⟩ := h
  exact ⟨sym,ee,normalize_shared sym p ee,fun k x _ => normalize_point sym p k x,
    f,ff,normalize_visible sym p ee ff,each,forward⟩

theorem normalize_equiv :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ∧
    (∀ k x, Q k e → (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    ∃ f, Q f f ∧
    (∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  refine ⟨fun old => ?_,normalize_inputs⟩
  obtain ⟨loop,K,L,s⟩ := shared_solve old
  obtain ⟨sym,_,_,_,f,ff,_,each,forward⟩ := old
  exact ⟨sym,loop,normalize_necessary s loop,f,ff,each,forward⟩

/-- Both global tests and point recognition are outputs. The second
    mark and the local existence and agreement tests remain explicit. -/
theorem normalize_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  shared_criterion.trans normalize_equiv

end

/-! ## RHEchoTests -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e a b k p s t v w x z : X}
variable {K L : X → X → X → Prop}
variable {A : X → X → Prop}

/-- The two incidence questions can be answered on an actual solution.
    Only this reverse implication uses the solution. -/
theorem echo_queries (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) := by
  obtain ⟨sym,ee,p,_⟩ := normalize_criterion.mp s
  have project := self_project (contact_direction_iff.mpr s)
  obtain ⟨_,K,L,sol⟩ := s
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨?_,fun a b off => (self_dichotomy w a b).resolve_left off⟩
  intro k x
  obtain ⟨a,ka,xa⟩ := project k x
  rcases echo_cases sym p ee a with z|⟨b,ab⟩
  · exact .inr (fun t kt xt => z t ((xa t kt).mp xt))
  obtain ⟨v,av,dirs,_⟩ := normalize_target sym p ab
  have kv := (dirs k).mp ka
  exact .inl ⟨v,kv,(xa v kv).mpr av⟩

end

/-! ## RHDiagNeeded -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k r s t u v x z : X}
variable {K L : X → X → X → Prop}
variable {A : X → X → Prop}

/-- Recover the tests from the solution. Commutation is proved from
    the turns on a single direction, before using any scalar field. -/
theorem diag_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f o d c, Q f f ∧ (∀ t, ¬ Q o t) ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    Q d e ∧ Q d f ∧ Q c e ∧ (∀ t, Contact.A Q d t → ¬ Q c t) ∧
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨probe,join⟩ := echo_queries s
  obtain ⟨sym,ee,norm,f,ff,each,send⟩ := normalize_criterion.mp s
  obtain ⟨_,across,_,eq,o,zero,_⟩ := shared_motion (Q:=Q) (e:=e) (f:=f)
    ⟨sym,ee,normalize_shared sym norm ee,fun k x _ => normalize_point sym norm k x,ff,
      normalize_visible sym norm ee ff,each,send⟩
  have r := echo_contact.mp ⟨sym,norm⟩
  have fe := across.1
  have both := lift_two_axes eq
  have total := (lift_equality.mp eq).1
  obtain ⟨_,d,de,df,_⟩ := total o
  obtain ⟨_,c,_,dc⟩ := each d
  have ce := ((incidence_match sym ee (normalize_axis sym norm ee)).mpr
    (dc.2 f e ff ee fe) Eq Eq (repeat_paired.mpr (sc_refl Q)) c f rfl rfl).mpr (sym _ _ df)
  have test := fun k x a u v (ke : Q k e) (_ : k = d ∨ Contact.A Q f x) =>
    send k x a u v ke
  have turn (x : X) (_ : Contact.A Q d x) : ∃ v, PathTurn Q f e x v := by
    obtain ⟨_,v,_,xv⟩ := each x
    exact ⟨v,xv⟩
  have comm := diag_line r zero ee ff fe probe join both de df test turn
  exact ⟨r,ee,probe,join,(diag_products r ee).mp comm.1,f,o,d,c,ff,zero,fe,both,
    de,df,ce,dc.1,diag_laws r zero ee fe both de df total test⟩

end

/-! ## RHCornerNeeded -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l r s t u v x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {A : X → X → Prop}

/-- The selected solution forces the failure of universal self-contact.
    It also gives the two reading laws at every representative of the
    joint row, and all projections including blank references. -/
theorem corner_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (¬ ∀ x y, Q x y → Q x x) ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, Q f f ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨r,ee,probe,join,cycle,f,o,d,c,ff,zero,fe,both,de,df,ce,dc,unit,assoc⟩ := diag_needed s
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have miss := corner_exclusive r zero ee ff fe probe both de df assoc ce dc
  refine ⟨r,ee,fun loops => miss (loops d e de),corner_project sym norm zero ee probe,
    join,cycle,f,ff,fe,both,?_⟩
  intro l le lf
  exact ⟨fun k a b ke h => corner_change sym norm both de df le lf (unit k a b ke h),
    fun a b z u v h i j => corner_change sym norm both de df le lf (assoc a b z u v
      (corner_change sym norm both le lf de df h) (corner_change sym norm both le lf de df i)
      (corner_change sym norm both le lf de df j))⟩

end

/-! ## RHSilenceColumn -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i k s t u v x y : X}
variable {h : X}
variable {A : X → X → Prop}

/-- At the first unit, equality of the second readings propagates
    to every direction meeting that unit. -/
theorem silence_column (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fs : Q f s)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (unique : ∀ a u v, CrossReading Q e f d e a u → CrossReading Q e f d e a v → Contact.Row Q u v)
    (xe : Q x e) (ye : Q y e) (xy : Contact.Agree Q f x y) (ke : Q k e) :
    Contact.Agree Q k x y := by
  obtain ⟨t,ft,xt⟩ := echo_self sym norm zero fs (probe f x)
  obtain ⟨a,ea,ta⟩ := echo_project sym norm zero ke (probe k t)
  obtain ⟨u,eu,xu⟩ := echo_project sym norm zero ke (probe k x)
  obtain ⟨v,ev,yv⟩ := echo_project sym norm zero ke (probe k y)
  have first : CrossReading Q e f k e a u :=
    ⟨.inl am_refl,ea,eu,t,x,ft,ta,(frame_directional sym).mpr (rb_shift_meet sym xe ee),xt,xu⟩
  have second : CrossReading Q e f k e a v :=
    ⟨.inl am_refl,ea,ev,t,y,ft,ta,(frame_directional sym).mpr (rb_shift_meet sym ye ee),
      fun i fi => (xy i fi).symm.trans (xt i fi),yv⟩
  have uv := unique a u v (unit k a u ke first) (unit k a v ke second)
  exact fun i ki => (xu i ki).trans ((uv i).trans (yv i ki).symm)

/-- Every test lies either in the second direction or in a
    direction with a representative contacting e. -/
theorem silence_cover (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) (x : X) :
    Contact.A Q f x ∨ ∃ k, Q k e ∧ Contact.A Q k x := by
  rcases probe e x with ⟨t,et,xt⟩|miss
  · obtain ⟨_,_,pair,h⟩ := echo_move sym norm ee et (sym _ _ xt)
    obtain ⟨k,kx⟩ := pair.2.1.2.1 x
    exact .inr ⟨k,sym _ _ ((pair.2.2 h kx).mpr (sym _ _ xt)),
      frame_direction.mpr (pair.2.1.aligned kx)⟩
  exact .inl ((orth x).mpr miss)

/-- A single contact with e reduces separation to one reading.
    This argument uses no displacement or turn. -/
theorem silence_unit (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fs : Q f s)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (unique : ∀ a u v, CrossReading Q e f d e a u → CrossReading Q e f d e a v → Contact.Row Q u v)
    (xe : Q x e) (ye : Q y e) (xy : Contact.Agree Q f x y) : Contact.Row Q x y := by
  intro t
  rcases silence_cover sym norm ee probe orth t with ft|⟨k,ke,kt⟩
  · exact xy t ft
  exact silence_column sym norm zero ee fs probe unit unique xe ye xy ke t kt

end

/-! ## RHSilenceExact -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i k n s t u v w x y z : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- Restrict the comparison equality to second inputs that have a
    representative. A reading includes just such a representative. -/
theorem silence_forward (same : ∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b)) (k a b : X) (ke : Q k e)
    (h : CrossReading Q e f k e a b) : CrossReading Q e f d e a b := by
  apply (same k a b ke ?_).mp h
  obtain ⟨_,_,_,t,_,ft,ta,_⟩ := h
  exact ⟨t,ft,ta⟩

/-- The reverse implication at k=e and a blank second input pins
    every output to the first unit. -/
theorem silence_return (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (zero : Origin Q o)
    (same : ∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b))
    (h : CrossReading Q e f d e o v) : Contact.Row Q e v := by
  have fo : Contact.A Q f o := .inr (fun g => Exists.elim g (fun i w => zero i w.2))
  obtain ⟨en,_,ev,_,x,_,_,xe,_,xv⟩ :=
    (same e o v ee ⟨o,fo,fun _ _ => Iff.rfl⟩).mpr h
  exact echo_separate sym norm ee en ev (fun i ei => (xe i ei).symm.trans (xv i ei))

/-- Scale a live input to the unit. The blank remains blank. -/
theorem silence_scale (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (ee : Q e e)
    (zero : Origin Q o)
    (same : ∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b))
    (us : Q u s) (h : CrossReading Q e f d u o v) : Contact.Row Q u v := by
  obtain ⟨_,_,pair,eu⟩ := echo_move sym norm ee h.1 us
  obtain ⟨w,wo⟩ := pair.1.2.1 o
  obtain ⟨i,iv⟩ := pair.1.2.1 v
  have row := silence_return sym norm ee ((sc_origin pair wo).mpr zero) same
    (corner_pair sym (rb_shift_back pair) eu wo iv h)
  exact rw_pair_congr pair eu iv row

/-- Set the last summand to zero. Association gives u + 0 = v
    and v + 0 = u. If both are blank their rows agree already. -/
theorem silence_determined (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (same : ∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b))
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (a u v : X) (h : CrossReading Q e f d e a u) (g : CrossReading Q e f d e a v) :
    Contact.Row Q u v := by
  have blank (k : X) : Contact.A Q k o := .inr (fun z => Exists.elim z (fun t n => zero t n.2))
  have ea := h.2.1
  have ao : CrossReading Q e f d a o a :=
    ⟨ea,blank e,ea,o,a,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
      fun t ft => ⟨fun hit => (echo_quiet sym norm ee fe ea ft hit).elim,fun hit => (zero t hit).elim⟩,
      fun _ _ => Iff.rfl⟩
  rcases echo_cases sym norm ee u with zu|⟨s,us⟩
  · rcases echo_cases sym norm ee v with zv|⟨t,vt⟩
    · exact fun t => ⟨fun hit => (zu t hit).elim,fun hit => (zv t hit).elim⟩
    exact am_rev (silence_scale sym norm ee zero same vt (assoc a o a v u ao g h))
  exact silence_scale sym norm ee zero same us (assoc a o a u v ao h g)

end

/-! ## RHSilenceGroup -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k n q r s t u v w x y z : X}
variable {g h : X}
variable {A H G : X → X → Prop}

/-- The left identity uses projection in the diagonal direction. -/
theorem silence_blank (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (de : Q d e) (df : Q d f) (ea : Contact.A Q e a) :
    CrossReading Q e f d o a a := by
  obtain ⟨t,ft,at'⟩ := echo_project sym norm zero df (probe d a)
  have eo : Contact.A Q e o := .inr (fun h => Exists.elim h (fun i g => zero i g.2))
  exact ⟨eo,ea,ea,t,t,ft,fun i di => (at' i di).symm,
    fun i ei => ⟨fun h => (echo_quiet sym norm (sym _ _ de) fe ei ft (sym _ _ h)).elim,
      fun h => (zero i h).elim⟩,fun _ _ => Iff.rfl,fun i di => (at' i di).symm⟩

/-- Associate with an arbitrary first input, including the blank. -/
theorem silence_assoc (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (ab : CrossReading Q e f d a b c) (xa : CrossReading Q e f d x a u)
    (xc : CrossReading Q e f d x c v) : CrossReading Q e f d u b v := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  rcases echo_cases sym norm ee x with blank|⟨s,xs⟩
  · have au := diag_unique r both de df (silence_blank sym norm blank fe probe de df ab.1) xa
    have cv := diag_unique r both de df (silence_blank sym norm blank fe probe de df ab.2.2.1) xc
    exact corner_name ab au am_refl cv
  exact corner_assoc r ee assoc xs ab xa xc

/-- A single paired change is the additive opposite everywhere
    on the axis. This uses commutation of products at one input. -/
theorem silence_negative (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (comm : hs_pair_order Q)
    (h : CrossReading Q e f d e n o) :
    ∃ H G, sc_pair Q H G ∧ ∀ x y, Contact.A Q e x → H x y → CrossReading Q e f d x y o := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have row {x} (zx : Origin Q x) : Contact.Row Q x o :=
    fun t => ⟨fun g => (zx t g).elim,fun g => (zero t g).elim⟩
  rcases echo_cases sym norm ee n with empty|⟨i,ni⟩
  · have bad := diag_unique r both de df (corner_one zero fe)
      (corner_name h am_refl (row empty) am_refl)
    exact (zero e ((bad e).mp ee)).elim
  obtain ⟨_,_,pair,en⟩ := echo_move sym norm ee h.2.1 ni
  refine ⟨_,_,pair,?_⟩
  intro x y ex xy
  rcases echo_cases sym norm ee x with blank|⟨s,xs⟩
  · have silent (k : X) : Contact.A Q k o := .inr (fun g => Exists.elim g (fun t w => zero t w.2))
    have oo : CrossReading Q e f d o o o :=
      ⟨silent e,silent e,silent e,o,o,silent f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
        fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    exact corner_name oo (am_rev (row blank)) (am_rev (row ((sc_origin pair xy).mp blank))) am_refl
  obtain ⟨_,_,q,ax⟩ := echo_move sym norm ee ex xs
  obtain ⟨b,nb⟩ := q.1.1 n
  obtain ⟨z,oz⟩ := q.1.1 o
  exact corner_name (corner_pair sym q ax nb oz h) am_refl (comm pair q en nb ax xy)
    (row ((sc_origin q oz).mp zero))

end

/-! ## RHSilenceSolve -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l s t x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Compute a diagonal value with an unnormalized second mark.
    Its contact with d suffices. -/
theorem silence_total (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (a b : X) (ea : Contact.A Q e a) (eb : Contact.A Q e b) :
    ∃ c, CrossReading Q e f d a b c := by
  obtain ⟨t,ft,bt⟩ := echo_project sym norm zero df (probe d b)
  have cross : ∃ x, Contact.Agree Q e a x ∧ Contact.Agree Q f t x :=
    echo_cross sym norm zero ee (sym _ _ df) fe (fun k i go => go (probe k i))
      (fun i j off go => go (join i j off)) a t (fun h => h)
  obtain ⟨x,ax,tx⟩ := cross
  obtain ⟨c,ec,xc⟩ := echo_project sym norm zero de (probe d x)
  exact ⟨c,ea,eb,ec,t,x,ft,fun i di => (bt i di).symm,fun i ei => (ax i ei).symm,
    fun i fi => (tx i fi).symm,xc⟩

/-- Reach the first unit from any live first value. -/
theorem silence_right (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (a s : X) (ea : Contact.A Q e a) (as' : Q a s) : ∃ b, CrossReading Q e f d a b e := by
  have off : ¬ Contact.A Q e d := fun h => echo_quiet sym norm ee fe h (.inl am_refl) df
  obtain ⟨x,xa,xe⟩ := corner_join sym norm join ee de off
    (corner_hit sym norm ee ea as') ⟨d,.inl am_refl,sym _ _ de⟩
  obtain ⟨t,ft,xt⟩ := echo_self sym norm zero (sym _ _ df) (probe f x)
  obtain ⟨b,eb,tb⟩ := echo_project sym norm zero de (probe d t)
  exact ⟨b,ea,eb,.inl am_refl,t,x,ft,tb,xa,xt,xe⟩

/-- Use the normalizing test of f, without assuming it is f. -/
theorem silence_left (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (de : Q d e) (df : Q d f)
    (ez : Contact.A Q e z) (zl : Q z l) : ∃ a, CrossReading Q e f d a e z := by
  have off : ¬ Contact.A Q f d := fun h => fe d h (sym _ _ de)
  have fd := sym _ _ df
  obtain ⟨t,ft,dir,_⟩ := normalize_target sym norm fd
  obtain ⟨x,xf,xz⟩ := corner_join sym norm join fd de off
    ⟨t,(dir f).mp (.inl am_refl),ft⟩ (corner_hit sym norm de ez zl)
  obtain ⟨a,ea,xa⟩ := echo_self sym norm zero ee (probe e x)
  exact ⟨a,ea,.inl am_refl,ez,f,x,.inl am_refl,
    (frame_directional sym).mpr (rb_shift_meet sym fd (sym _ _ de)),xa,xf,xz⟩

end

/-! ## RHSilenceOpposite -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l n r s t u v x y z : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- If the unit law is idempotent then every live row contacts
    itself, including the original unnormalized mark f. -/
theorem silence_loops (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (back : ∀ a s, Contact.A Q e a → Q a s → ∃ b, CrossReading Q e f d a b e)
    (id : CrossReading Q e f d e e e) :
    ∀ x y, Q x y → Q x x := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have thin (i j : X) (ei : Contact.A Q e i) (ij : Q i j) : Contact.Row Q i e := by
    obtain ⟨x,h⟩ := silence_left sym norm zero ee fe probe join de df ei ij
    rcases echo_cases sym norm ee x with empty|⟨s,xs⟩
    · exact diag_unique r both de df h (corner_zero r empty ee fe de df)
    obtain ⟨_,_,pair,ex⟩ := echo_move sym norm ee h.1 xs
    obtain ⟨_,g⟩ := back x s h.1 xs
    have xx := corner_pair sym pair ex ex ex id
    exact diag_unique r both de df (corner_assoc r ee assoc xs g xx h) g
  exact fun _ _ => corner_loops sym norm ee thin

/-- Absorption of a live summand forces idempotence, even before
    a unit on the second direction has been constructed. -/
theorem silence_absorb (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (zl : Q z l) (h : CrossReading Q e f d e z e) : CrossReading Q e f d e e e := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨x,xe⟩ := silence_left sym norm zero ee fe probe join de df h.2.1 zl
  have zz : CrossReading Q e f d z z z := by
    rcases echo_cases sym norm ee x with empty|⟨s,xs⟩
    · have ze := diag_unique r both de df xe (corner_zero r empty ee fe de df)
      exact corner_name h (am_rev ze) am_refl (am_rev ze)
    exact corner_assoc r ee assoc xs h xe xe
  obtain ⟨_,_,pair,move⟩ := echo_move sym norm ee h.2.1 zl
  exact corner_pair sym (rb_shift_back pair) move move move zz

/-- Either f itself is a unit or the first unit has an additive
    opposite. This split does not test f for self-contact. -/
theorem silence_opposite (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (fill : ∀ a b, Contact.A Q e a → Contact.A Q e b → ∃ c, CrossReading Q e f d a b c) :
    Q f f ∨ ∃ n, CrossReading Q e f d e n o := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have back := silence_right sym norm zero ee fe probe join de df
  have u : Contact.A Q e e := .inl am_refl
  obtain ⟨a,dbl⟩ := fill e e u u
  have done {i j} (h : CrossReading Q e f d e i j) (zj : Origin Q j) :
      ∃ n, CrossReading Q e f d e n o :=
    ⟨i,corner_name h am_refl am_refl (fun t => ⟨fun g => (zj _ g).elim,fun g => (zero _ g).elim⟩)⟩
  rcases echo_cases sym norm ee a with empty|⟨s,as'⟩
  · exact .inr (done dbl empty)
  obtain ⟨b,ab⟩ := back a s dbl.2.2.1 as'
  obtain ⟨z,eb⟩ := fill e b u ab.2.1
  rcases echo_cases sym norm ee z with blank|⟨l,zl⟩
  · exact .inr (done eb blank)
  obtain ⟨v,ez⟩ := fill e z u eb.2.2.1
  have ve := diag_unique r both de df (assoc e b z a v eb dbl ez) ab
  have id := silence_absorb r zero ee fe probe join both de df assoc zl
    (corner_name ez am_refl am_refl ve)
  exact .inl (silence_loops r zero ee fe probe join both de df assoc back id f d (sym _ _ df))

end

/-! ## RHSilenceSquare -/
section
variable {X : Type} {Q : X → X → Prop}
variable {f a b c i j s t u v w x y z : X}
variable {A H G : X → X → Prop}

/-- Composing the two partners gives one contact-preserving
    transformation in both slots. -/
theorem silence_product (sym : ∀ x y, Q x y → Q y x)
    (comm : hs_pair_order Q) (pair : sc_pair Q H G) :
    sc_pair Q (fun x y => ∃ t, H x t ∧ G t y) (fun x y => ∃ t, H x t ∧ G t y) := by
  have back := sc_swap sym pair
  have prod := sc_join pair back
  refine ⟨prod.1,prod.1,?_⟩
  intro x y i j xi yj
  obtain ⟨a,ya,aj⟩ := yj
  obtain ⟨b,yb⟩ := pair.2.1.1 y
  obtain ⟨c,bc⟩ := pair.1.1 b
  have row := comm pair back ya aj yb bc
  exact (prod.2.2 xi ⟨b,yb,bc⟩).trans (rw_column sym row).symm

/-- On every live direction there are two contacting representatives
    linked by one comparison acting identically on both slots. -/
theorem silence_pair (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (comm : hs_pair_order Q)
    (fs : Q f s) :
    ∃ H u v, sc_pair Q H H ∧ Contact.A Q f u ∧ Contact.A Q f v ∧ H u v ∧ Q u v := by
  obtain ⟨a,fa,dir,_⟩ := normalize_target sym norm fs
  obtain ⟨H,G,u,pair,fu,ua⟩ := ((echo_orbit sym norm fs a).mp
    ((dir f).mp (.inl am_refl))).resolve_left (fun z => z f (sym _ _ fa))
  obtain ⟨v,av⟩ := pair.2.1.1 a
  exact ⟨_,u,v,silence_product sym comm pair,frame_direction.mpr (pair.1.aligned fu),
    frame_direction.mpr ((pair.2.1.2.2 av f).mp (frame_direction.mp ((dir f).mp (.inl am_refl)))),
    ⟨a,ua,av⟩,(pair.2.2 fu av).mp fa⟩

/-- The square fixes every row, because it fixes a positive cell. -/
theorem silence_square (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q) (pair : sc_pair Q H H)
    (uv : H u v) (hit : Q u v) (xi : H x i) (ij : H i j) : Contact.Row Q x j := by
  obtain ⟨w,vw⟩ := pair.1.1 v
  have wv := sym _ _ ((pair.2.2 uv vw).mp hit)
  exact echo_pin sym norm (repeat_paired.mpr (sc_join pair pair)) ⟨v,uv,vw⟩ ⟨i,xi,ij⟩ hit wv

end

/-! ## RHSilenceTransfer -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k r s t u v x y : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- Transfer all first arguments to d. Scale a live one from e.
    A blank one leaves the second value unchanged. -/
theorem silence_transfer (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (ke : Q k e) (h : CrossReading Q e f k a b c) :
    CrossReading Q e f d a b c := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  rcases echo_cases sym norm ee a with blank|⟨s,hit⟩
  · obtain ⟨_,eb,ec,t,x,ft,tb,xa,xt,xc⟩ := h
    have fx := (perp x).2.mpr (fun i ei g => blank i ((xa i ei).mp g))
    obtain ⟨v,fv,dir,_⟩ := normalize_target sym norm (sym _ _ df)
    have same := echo_separate sym norm fv fx ft
      (fun i vi => xt i (local_incidence ((dir i).mpr (local_incidence vi))))
    have bc := echo_separate sym norm (sym _ _ ke) eb ec
      (fun i ki => (tb i ki).symm.trans ((same i).symm.trans (xc i ki)))
    exact corner_name (silence_blank sym norm blank ((perp e).1.mp (.inl am_refl))
      probe de df eb) am_refl am_refl bc
  obtain ⟨_,_,pair,ea⟩ := echo_move sym norm ee h.1 hit
  obtain ⟨i,ib⟩ := pair.1.2.1 b
  obtain ⟨j,jc⟩ := pair.1.2.1 c
  exact corner_pair sym pair ea ib jc (unit k i j ke
    (corner_pair sym (rb_shift_back pair) ea ib jc h))

/-- Replacing the second mark by a live point on its direction
    preserves the entire reading relation. -/
theorem silence_replace (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (fs : Q f s)
    (fu : Contact.A Q f u) (ui : Q u i) (h : CrossReading Q e f k a b c) :
    CrossReading Q e u k a b c := by
  have dir := echo_line sym norm fs fu ui
  obtain ⟨ea,eb,ec,t,x,ft,tb,xa,xt,xc⟩ := h
  exact ⟨ea,eb,ec,t,x,(dir t).mp ft,tb,xa,fun j uj => xt j ((dir j).mpr uj),xc⟩

/-- At the new joint point we have a total reading. Transfer to d
    and uniqueness there make the change of joint point reversible. -/
theorem silence_reverse (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (fu : Contact.A Q f u) (uu : Q u u) (ke : Q k e) (ku : Q k u)
    (h : CrossReading Q e f d a b c) : CrossReading Q e u k a b c := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have dir := echo_line sym norm (sym _ _ df) fu uu
  have quiet (i : X) (ui : Contact.A Q u i) := (perp e).1.mp (.inl am_refl) i ((dir i).mpr ui)
  obtain ⟨v,g⟩ := silence_total sym norm zero ee quiet probe join ke ku a b h.1 h.2.1
  have g' := silence_replace sym norm uu (local_incidence fu) (sym _ _ df) g
  have vc := diag_unique r both de df (silence_transfer r ee perp probe de df unit ke g') h
  exact corner_name g am_refl am_refl vc

end

/-! ## RHExactConverse -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m p r s t u v w x y z : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- Translate the first input to the blank. All equalizing
    directions are then silent on the same translated difference.
    This uses only the existing marked construction. -/
theorem exact_equalize (w : rw_marked Q e o f M D P) :
    ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l := by
  intro x y
  obtain ⟨k,nk,same⟩ := rsl_join w x y
  obtain ⟨t,kt⟩ := (ag_classify w k).resolve_left nk
  refine ⟨k,t,kt,(frame_directional w.1).mpr same,?_⟩
  intro l read
  obtain ⟨_,m,ox⟩ := rsl_move w x
  obtain ⟨z,zy⟩ := m.onto y
  have zero := ra_origin w
  rcases ag_classify w z with blank|⟨s,zs⟩
  · exact .inl (pmx_row w.1 (pmx_of m) ox zy (fun i =>
      ⟨fun oi => (zero i oi).elim,fun zi => (blank i zi).elim⟩))
  right
  rcases ag_classify w l with blank|⟨u,lu⟩
  · exact .inr (fun ⟨i,_,li⟩ => blank i li)
  have nz : ¬ Origin Q z := fun h => h s zs
  have nl : ¬ Origin Q l := fun h => h u lu
  have kz : sx_quiet Q k z := fun i ki zi =>
    zero i (((m.compare nk ox zy).mpr same i ki).mpr zi)
  have lz : sx_quiet Q l z := fun i li zi =>
    zero i (((m.compare nl ox zy).mpr ((frame_directional w.1).mp read) i li).mpr zi)
  exact frame_direction.mpr (af_shorten w nk nz (af_back w nz kz) (af_back w nz lz))

/-- The comparison does not depend on the scale of the second
    representative. It only has to be live. -/
theorem exact_transfer (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (fg : Contact.A Q f g) (le : Q l e) (lg : Q l g)
    (h : CrossReading Q e f d a b c) : CrossReading Q e g l a b c := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have gf := sym _ _ lg
  have fs := sym _ _ df
  have dir := echo_line sym p fs fg gf
  have quiet (i : X) (gi : Contact.A Q g i) := (perp e).1.mp (.inl am_refl) i ((dir i).mpr gi)
  obtain ⟨v,out⟩ := silence_total sym p zero ee quiet probe join le lg a b h.1 h.2.1
  have old := silence_replace sym p gf (local_incidence fg) fs out
  have vc := diag_unique r both de df (silence_transfer r ee perp probe de df unit le old) h
  exact corner_name out am_refl am_refl vc

end

/-! ## RHExactReading -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k p r t u v w x z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Blank first input. Transfer at the unit is a special case of
    consistency of the two orders of reading. -/
theorem exact_unit (zero : Origin Q o)
    (fe : ∀ i, Contact.A Q f i → ¬ Q e i)
    (quiet : ∀ i, Contact.A Q f i → ∀ j, Contact.A Q e j → ¬ Q i j)
    (law : ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v) :
    ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b := by
  intro k a b ke h
  have keep := h
  obtain ⟨_,ea,_,t,_,ft,ta,_⟩ := keep
  have row : CrossReading Q e f k o a a :=
    ⟨.inr (fun ⟨j,_,oj⟩ => zero j oj),ea,ea,t,t,ft,ta,
      fun i ei => ⟨fun ti => (quiet t ft i ei ti).elim,fun oi => (zero i oi).elim⟩,
      fun _ _ => Iff.rfl,ta⟩
  exact law k o a a e b ke row (corner_one zero fe) h

/-- At k=d the same comparison gives association. The last output
    is constructed before its value is compared. -/
theorem exact_assoc (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (fill : ∀ a b, Contact.A Q e a → Contact.A Q e b → ∃ c, CrossReading Q e f d a b c)
    (law : ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v) :
    ∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v := by
  intro a b z u v az eu ev
  obtain ⟨w,uw⟩ := fill u b eu.2.2.1 az.2.1
  have wv := diag_unique r both de df (law d a b z u w de az eu uw) ev
  exact corner_name uw am_refl am_refl wv

/-- Conversely the two earlier reading laws give the single rule
    at all k meeting e, including k=e. -/
theorem exact_reading (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (assoc : ∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) :
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  intro k a b z u v ke az eu uv
  have az' := silence_transfer r ee perp probe de df unit ke az
  have uv' := silence_transfer r ee perp probe de df unit ke uv
  obtain ⟨w,ew⟩ := silence_total sym p zero ee ((perp e).1.mp (.inl am_refl))
    probe join de df e z (.inl am_refl) az.2.2.1
  have wv := diag_unique r both de df (assoc a b z u w az' eu ew) uv'
  exact corner_name ew am_refl am_refl wv

end

/-! ## RHExactInputs -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d k l p r s t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Recover both reading laws with the very same f at every
    joint point. The exception is excluded by an actual nonloop. -/
theorem exact_supply (h : Q e e ∧ (∃ x y, ¬ Q x y) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v) :
    (∃ d t, Q d t ∧ ¬ Q d d) ∧
    ((∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) := by
  obtain ⟨ee,miss,read,equalize,law⟩ := h
  obtain ⟨r,comm,⟨o,zero⟩,project,join,polar,two,no⟩ :=
    exact_geometry ee ⟨miss,read,equalize⟩
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨f,s,fs,perp⟩ := polar e e ee
  have fe := (perp e).1.mp (.inl am_refl)
  have quiet (x : X) := (perp x).2.mp
  have off := echo_off sym p ee fe (.inl am_refl) (.inl am_refl) ee fs
  have both := two e e f ee off
  obtain ⟨d,ed,fd⟩ := join e f off
  have de := sym _ _ ed
  have df := sym _ _ fd
  have probe := (corner_search sym p ee fe project).2
  refine ⟨⟨d,e,de,no e d f ee de df (fe f (.inl am_refl))⟩,
    r,ee,project,join,(diag_products r ee).mp comm,f,perp,?_⟩
  intro k ke kf
  have consistent := law f k (quiet f (.inl am_refl)) ke kf
  exact ⟨exact_unit zero fe quiet consistent,
    exact_assoc r both ke kf (silence_total sym p zero ee fe probe join ke kf) consistent⟩

end

/-! ## RHLivePin -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k l p r t u v w x y z : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- Set k=e and b equal to the blank. The reverse direction of
    the composition equality forces a unique output row at the unit. -/
theorem live_unique (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q) (zero : Origin Q o) (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (law : ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (a u v : X) (au : CrossReading Q e f d e a u)
    (av : CrossReading Q e f d e a v) : Contact.Row Q u v := by
  have ea := au.2.1
  have blank (k : X) : Contact.A Q k o := .inr (fun h => Exists.elim h (fun i g => zero i g.2))
  have ao : CrossReading Q e f e a o a :=
    ⟨ea,blank e,ea,o,a,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
      fun t ft => ⟨fun hit => (echo_quiet sym p ee fe ea ft hit).elim,fun hit => (zero t hit).elim⟩,
      fun _ _ => Iff.rfl⟩
  obtain ⟨eu,_,ev,_,_,_,_,xu,_,xv⟩ := (law e a o a u v ee ao au).mpr av
  exact echo_separate sym p ee eu ev (fun t et => (xu t et).symm.trans (xv t et))

/-- If x meets e and every contact of e also contacts x, then x
    cannot be off its direction. Otherwise moving x by an arbitrary
    live scale and comparing at a common contact fixes that scale.
    This would force every live row to contact itself. -/
theorem live_pin (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q) (ee : Q e e)
    (change : ¬ ∀ a b, Q a b → Q a a) (xe : Q x e)
    (keep : ∀ k, Q k e → Q k x) : ¬ ¬ Contact.Row Q x e := by
  intro no
  apply change
  have thin (i j : X) (ei : Contact.A Q e i) (ij : Q i j) : Contact.Row Q i e := by
    obtain ⟨_,_,pair,move⟩ := echo_move sym p ee ei ij
    obtain ⟨u,xu⟩ := pair.1.1 x
    obtain ⟨w,ew⟩ := pair.2.1.1 e
    have ux := (pair.2.2 xu ew).mp xe
    have ax := frame_direction.mpr (pair.1.aligned xu)
    apply probe_stable sym p ee ei (.inl am_refl)
    intro bad
    have au : Contact.A Q e u := by
      right
      rintro ⟨k,ek,uk⟩
      exact bad (am_rev (echo_pin sym p (repeat_paired.mpr pair) xu move
        (sym _ _ (keep k (sym _ _ ek))) uk))
    have ex := (echo_line sym p ee au ux x).mpr (local_incidence ax)
    exact no (ge_touch (frame_direction.mp ex) ee xe |> am_rev)
  exact fun _ _ => corner_loops sym p ee thin

/-- A joint contact d cannot read blank on any live direction
    which is silent at e. The auxiliary joint test is used only
    under negation. -/
theorem live_detect (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (de : Q d e) (df : Q d f) (miss : ¬ Q e f)
    (kt : Q k t) (quiet : ∀ b, Contact.A Q e b → ¬ Q k b)
    (silent : ∀ b, Contact.A Q k b → ¬ Q d b) : False := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have ke (b : X) (kb : Contact.A Q k b) (eb : Q e b) :=
    echo_quiet sym p kt quiet kb (.inl am_refl) (sym _ _ eb)
  apply echo_off sym p ee ke (.inl am_refl) (.inl am_refl) ee kt
  right
  rintro ⟨l,el,kl⟩
  have rule := law k l quiet (sym _ _ el) (sym _ _ kl)
  have unit := exact_unit zero ke (fun _ kb _ eb => echo_quiet sym p kt quiet kb eb)
    (fun u a b z i j ue az ei => (rule u a b z i j ue az ei).mp)
  have only := live_unique sym p zero ee ke rule
  have ed : Contact.Agree Q k e d :=
    fun b kb => ⟨fun h => (ke b kb h).elim,fun h => (silent b kb h).elim⟩
  apply live_pin sym p ee change de _ (fun row => miss ((row f).mp df))
  intro u ue
  exact sym _ _ ((silence_column sym p zero ee kt probe unit only ee de ed ue u
    (.inl am_refl)).mp (sym _ _ ue))

end

/-! ## RHLiveOpposite -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k n p r s t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Match the joint point with the blank. Its equalizing reference
    must have a positive first reading, so we can normalize it. -/
theorem live_opposite (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f) :
    ∃ n s, Q n s ∧ CrossReading Q e f d e n o := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨k,t,kt,same⟩ := eq d o
  have silent (b : X) (kb : Contact.A Q k b) (db : Q d b) := zero b ((same b kb).mp db)
  rcases probe e k with ⟨i,ei,ki⟩|none
  · obtain ⟨_,_,pair,move⟩ := echo_move sym p ee ei (sym _ _ ki)
    obtain ⟨x,xk⟩ := pair.2.1.2.1 k
    have xe := sym _ _ ((pair.2.2 move xk).mpr (sym _ _ ki))
    have kx := frame_direction.mpr ((pair.2.1.2.2 xk k).mpr am_unit)
    have xo : Contact.Agree Q d x o := by
      intro b db
      exact ⟨fun xb => (echo_quiet sym p de silent db kx (sym _ _ xb)).elim,
        fun ob => (zero b ob).elim⟩
    obtain ⟨u,fu,xu⟩ := echo_self sym p zero (sym _ _ df) (probe f x)
    obtain ⟨n,en,un⟩ := echo_project sym p zero de (probe d u)
    have h : CrossReading Q e f d e n o :=
      ⟨.inl am_refl,en,.inr (fun ⟨a,_,oa⟩ => zero a oa),u,x,fu,un,
        echo_read sym p ee (.inl am_refl) xe ee,xu,xo⟩
    rcases echo_cases sym p ee n with blank|⟨s,ns⟩
    · have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
        echo_quiet sym p (sym _ _ df) quiet fb (.inl am_refl) (sym _ _ eb)
      have no : Contact.Row Q n o :=
        fun b => ⟨fun nb => (blank b nb).elim,fun ob => (zero b ob).elim⟩
      have eo := live_unique sym p zero ee fe (law f d quiet de df) o e o
        (corner_one zero fe) (corner_name h am_refl no am_refl)
      exact (zero e ((eo e).mp ee)).elim
    exact ⟨n,s,ns,h⟩
  exact (live_detect r zero ee probe change law de df
    (fun ef => quiet e (.inl am_refl) (sym _ _ ef)) kt none silent).elim

/-- With a live opposite n, the two orders with a=n turn a blank
    first input into an ordinary unit reading. The intermediate
    intersection is needed only to contradict distinct output rows. -/
theorem live_zero (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f)
    (ke : Q k e) (h : CrossReading Q e f k o b z) : Contact.Row Q b z := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have rule := law f d quiet de df
  have fe (t : X) (ft : Contact.A Q f t) (et : Q e t) :=
    echo_quiet sym p (sym _ _ df) quiet ft (.inl am_refl) (sym _ _ et)
  obtain ⟨n,_,_,neg⟩ := live_opposite r zero ee probe change law eq quiet de df
  have backup := h
  obtain ⟨eo,eb,ez,t,_,ft,tb,_⟩ := backup
  have id : CrossReading Q e f k o b b :=
    ⟨eo,eb,eb,t,t,ft,tb,fun i ei =>
      ⟨fun ti => (echo_quiet sym p (sym _ _ df) quiet ft ei ti).elim,fun oi => (zero i oi).elim⟩,
      fun _ _ => Iff.rfl,tb⟩
  apply probe_stable sym p ee eb ez
  intro no
  apply echo_cross sym p zero ee (sym _ _ df) fe (fun i j next => next (probe i j))
    (fun _ _ off next => off (.inr next)) n t
  rintro ⟨x,nx,tx⟩
  obtain ⟨c,ec,xc⟩ := echo_project sym p zero ke (probe k x)
  have nc : CrossReading Q e f k n b c :=
    ⟨neg.2.1,eb,ec,t,x,ft,tb,fun i ei => (nx i ei).symm,fun i fi => (tx i fi).symm,xc⟩
  exact no (live_unique sym p zero ee fe rule c b z
    ((rule k n b c o b ke nc neg).mp id) ((rule k n b c o z ke nc neg).mp h))

end

/-! ## RHLiveCancel -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k n p r s t u v w x y z : X}
variable {g h : X}
variable {A H : X → X → Prop}

/-- At any k meeting e, the equation with first input e and
    blank output has at most one second input row. A single
    comparison moving e to its opposite works for every k. -/
theorem live_cancel (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f)
    (ke : Q k e) (a b : X) (ha : CrossReading Q e f k e a o)
    (hb : CrossReading Q e f k e b o) : Contact.Row Q a b := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨n,s,ns,neg⟩ := live_opposite r zero ee probe change law eq quiet de df
  obtain ⟨H,_,pair,en⟩ := echo_move sym p ee neg.2.1 ns
  obtain ⟨u,au⟩ := pair.1.1 a
  obtain ⟨v,bv⟩ := pair.1.1 b
  obtain ⟨w,ow⟩ := pair.1.1 o
  have zw := (sc_origin pair ow).mp zero
  have wo : Contact.Row Q w o := fun i => ⟨fun h => (zw i h).elim,fun h => (zero i h).elim⟩
  have fe (i : X) (fi : Contact.A Q f i) (ei : Q e i) :=
    echo_quiet sym p (sym _ _ df) quiet fi (.inl am_refl) (sym _ _ ei)
  have pin {x y} (xy : H x y) (h : CrossReading Q e f k e x o) : Contact.Row Q y e := by
    have ny := corner_name (corner_pair sym pair en xy ow h) am_refl am_refl wo
    have oy := (law f d quiet de df k n y o o e ke ny neg).mpr (corner_one zero fe)
    exact live_zero r zero ee probe change law eq quiet de df ke oy
  have ue := pin au ha
  have ve := pin bv hb
  have back := rb_shift_back pair
  exact rw_pair_congr back au bv (fun i => (ue i).trans (ve i).symm)

/-- A live direction k meeting e has at most one silent row
    normalized at e. The comparison at f can be read through k
    unless k was e itself. -/
theorem live_normal (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (ke : Q k e) (xe : Q x e) (ye : Q y e)
    (kx : ∀ i, Contact.A Q k i → ¬ Q x i)
    (ky : ∀ i, Contact.A Q k i → ¬ Q y i) : Contact.Row Q x y := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have silent {a} (ka : ∀ i, Contact.A Q k i → ¬ Q a i) : Contact.Agree Q k a o :=
    fun i ki => ⟨fun ai => (ka i ki ai).elim,fun oi => (zero i oi).elim⟩
  rcases probe f k with ⟨t,ft,kt⟩|empty
  · obtain ⟨u,fu,xu⟩ := echo_self sym p zero (sym _ _ df) (probe f x)
    obtain ⟨v,fv,yv⟩ := echo_self sym p zero (sym _ _ df) (probe f y)
    obtain ⟨a,ea,ua⟩ := echo_project sym p zero ke (probe k u)
    obtain ⟨b,eb,vb⟩ := echo_project sym p zero ke (probe k v)
    have eo : Contact.A Q e o := .inr (fun h => Exists.elim h (fun i g => zero i g.2))
    have ab := live_cancel r zero ee probe change law eq quiet de df ke a b
      ⟨.inl am_refl,ea,eo,u,x,fu,ua,echo_read sym p ee (.inl am_refl) xe ee,xu,silent kx⟩
      ⟨.inl am_refl,eb,eo,v,y,fv,vb,echo_read sym p ee (.inl am_refl) ye ee,yv,silent ky⟩
    have uv := echo_separate sym p (sym _ _ kt)
      ((echo_line sym p (sym _ _ df) ft (sym _ _ kt) u).mp fu)
      ((echo_line sym p (sym _ _ df) ft (sym _ _ kt) v).mp fv)
      (fun i ki => (ua i ki).trans ((ab i).trans (vb i ki).symm))
    exact both x y (echo_read sym p ee (.inl am_refl) xe ye)
      (fun i fi => (xu i fi).trans ((uv i).trans (yv i fi).symm))
  have ek := both e k (echo_read sym p ee (.inl am_refl) ee ke)
    (fun i fi => ⟨fun ei => (echo_quiet sym p (sym _ _ df) quiet fi
      (.inl am_refl) (sym _ _ ei)).elim, fun ki => (empty i fi ki).elim⟩)
  exact (kx e (.inl ek) xe).elim

end

/-! ## RHLiveSilent -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k p r s t u v x y z : X}
variable {h : X}
variable {A : X → X → Prop}

/-- The local blank test at e is now a theorem. Project both
    measurements to e and use the blank first-input calculation. -/
theorem live_test (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) :
    ∀ f i j r, (∀ b, Contact.A Q e b → ¬ Q f b) →
        (∀ b, Contact.A Q e b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r e → Contact.Agree Q r i j := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  intro f i j k quiet miss h ke
  rcases echo_cases sym p ee f with empty|⟨s,fs⟩
  · exact fun b _ => h.1 b (.inr (fun ⟨t,ft,_⟩ => empty t ft))
  obtain ⟨b,eb,jb⟩ := echo_project sym p zero ke (probe k j)
  obtain ⟨z,ez,iz⟩ := echo_project sym p zero ke (probe k i)
  have read : CrossReading Q e f k o b z :=
    ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),eb,ez,j,i,exact_axis sym fs h,jb,
      fun a ea => ⟨fun ia => (miss a ea ia).elim,fun oa => (zero a oa).elim⟩,h.1,iz⟩
  have bz : Contact.Row Q b z := by
    apply probe_stable sym p ee eb ez
    intro no
    apply echo_off sym p fs quiet (.inl am_refl) (.inl am_refl) fs ee
    right
    rintro ⟨d,fd,ed⟩
    exact no (live_zero r zero ee probe change law eq quiet (sym _ _ ed) (sym _ _ fd) ke read)
  exact fun a ka => (iz a ka).trans ((bz a).symm.trans (jb a ka).symm)

/-- The common reading of e and a live silent f must be positive.
    This constructs the joint point needed to separate rows. -/
theorem live_joint (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ee : Q e e) (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) (fs : Q f s)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) :
    ∃ d, Q d e ∧ Q d f := by
  obtain ⟨k,t,kt,same⟩ := eq e f
  rcases probe k e with ⟨d,kd,ed⟩|none
  · exact ⟨d,sym _ _ ed,sym _ _ ((same d kd).mp ed)⟩
  have fk := (orth k).mpr (fun b eb kb => echo_quiet sym p ee none eb (.inl am_refl) (sym _ _ kb))
  obtain ⟨a,fa,dir,_⟩ := normalize_target sym p fs
  have ka := (echo_line sym p fs fk kt a).mp ((dir f).mp (.inl am_refl))
  exact (none a ka ((same a ka).mpr fa)).elim

end

/-! ## RHSilenceZero -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k r s t u v x y : X}
variable {g h : X}
variable {A : X → X → Prop}

/-- The two perpendicular directions can also be recovered from
    the older row-separation condition. A live second mark suffices. -/
theorem silence_perp (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fs : Q f s)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) :
    ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have ef (t : X) (et : Contact.A Q e t) (ft : Q f t) :=
    echo_quiet sym norm ee fe et (.inl am_refl) (sym _ _ ft)
  intro x
  exact ⟨⟨fun ex _ ft => echo_quiet sym norm ee fe ex ft,
    fun miss => echo_silent r zero fs ee ef probe (fun a b h g => both a b g h) miss⟩,
    ⟨fun fx _ et => echo_quiet sym norm fs ef fx et,
     fun miss => echo_silent r zero ee fs fe probe both miss⟩⟩

/-- The right blank leaves the first value unchanged, even if
    different points could have the same two marked readings. -/
theorem silence_zero (zero : Origin Q o)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (ea : Contact.A Q e a) : CrossReading Q e f d a o a := by
  have blank (k : X) : Contact.A Q k o :=
    .inr (fun h => Exists.elim h (fun t g => zero t g.2))
  exact ⟨ea,blank e,ea,o,a,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
    fun t ft => ⟨fun h => ((perp a).1.mp ea t ft h).elim,fun h => (zero t h).elim⟩,
    fun _ _ => Iff.rfl⟩

theorem silence_value (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (de : Q d e) (df : Q d f)
    (h : CrossReading Q e f d a o u) : Contact.Row Q a u := by
  obtain ⟨ea,_,eu,t,x,ft,to',xa,xt,xu⟩ := h
  have fo : Contact.A Q f o := .inr (fun h => Exists.elim h (fun i g => zero i g.2))
  have row := echo_separate sym norm (sym _ _ df) ft fo to'
  have ex := (perp x).1.mpr (fun i fi hi => zero i ((row i).mp ((xt i fi).mp hi)))
  have ax := echo_separate sym norm ee ex ea xa
  have ux := echo_separate sym norm (sym _ _ de) ex eu xu
  exact fun i => (ax i).symm.trans (ux i)

/-- Associate at the blank. Two outputs u,v for the same e + a
    give a reading u + 0 = v, whence the outputs have equal rows. -/
theorem silence_unique (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (zero : Origin Q o)
    (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (de : Q d e) (df : Q d f)
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v)
    (a u v : X) (h : CrossReading Q e f d e a u) (g : CrossReading Q e f d e a v) :
    Contact.Row Q u v :=
  silence_value sym norm zero ee perp de df
    (assoc a o a u v (silence_zero zero perp h.2.1) h g)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
