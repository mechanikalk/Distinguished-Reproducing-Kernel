import TraceStages

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R M D P M' D' P' : X → X → Prop}
variable {K L K' L' : X → X → X → Prop} {e o f i p g : X}

/-- The two possible orders of the compact comparison give one set of
pairings. The second alternative conjugates the pairing before evaluation. -/
def LabelCoefficients (Q : X → X → Prop) (e o k a : X) : Prop :=
  Aligned Q e a ∧ (ac_shift Q e o a k ∨ ∃ b, am_star Q e o a b ∧ ac_shift Q e o b k)

/-- Prescribe two pairings independently. The first ray is nonzero and
the second vector lies outside it. -/
theorem label_independent (w : rw_marked Q e o f M D P) {x y a b : X}
    (nx : ¬ Origin Q x) (ind : ¬ ∃ t, am_mul Q e o t x y)
    (aa : Aligned Q e a) (bb : Aligned Q e b) :
    ∃ z, ap_value Q e o z x a ∧ ap_value Q e o z y b := by
  obtain ⟨d,u,v,dx,uv,vx⟩ := hs_ray_split w x y
  have nv : ¬ SameRow Q v o := fun vo =>
    ind ⟨d,am_move w dx am_refl am_refl ((rc_add_zero w vo).mp uv)⟩
  have xv := ap_swap w vx am_star_zero
  have zero : ∀ {t r s}, am_mul Q e o t r s → am_mul Q e o t o o := by
    intro t r s h
    obtain ⟨j,m,_⟩ := am_total w (ad_axis w h) o
    exact am_move w m am_refl am_refl ((am_zero w m).mpr (.inr am_refl))
  have vu := ap_swap w (ap_linear w xv dx (zero dx)) am_star_zero
  obtain ⟨c,vv,_⟩ := ap_total w v v
  have vy := ah_add_right w vu vv uv (an_swap w ((rc_add_zero w am_refl).mpr am_refl))
  have nc : ¬ SameRow Q c o := fun co => nv ((ah_anisotropic w vv).mp co)
  obtain ⟨r,rx⟩ := rpb_fibre w nx aa
  obtain ⟨_,s,z,m,rs,zy⟩ := calibration_adjust w bb vy nc r
  exact ⟨z,ap_add w rx (ap_linear w vx m (zero m)) rs
    ((rc_add_zero w am_refl).mpr am_refl),zy⟩

/-- A single output absent from the singleton records already identifies
the blank. Independent points have a common neighbour and distinct rows.
The last conclusion is one direction of the disjointness test on lines. -/
def LabelFibreLaw (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  ∀ (H : X → Prop) k,
    let T := thermal_rebuild_trace (PairedOutputs Q e o K L) H
    TraceOnlyPair T k →
    let B := fun x y => T x y k
    let W := LabelCoefficients Q e o k
    (∃ a, W a) ∧ (∀ a, W a → ¬ SameRow Q a o) ∧
    (∀ x y a, ap_value Q e o x y a → (B x y ↔ W a)) ∧
    (∀ x, (∀ t, ¬ B x t) ↔ SameRow Q x o) ∧
    (∀ x y, ¬ SameRow Q x o → (¬ ∃ t, am_mul Q e o t x y) →
      (∃ z, B x z ∧ B y z) ∧ ∃ z, B x z ∧ ¬ B y z) ∧
    ∀ b x, ¬ SameRow Q b o →
      (∃ t, (∃ z, B t z) ∧ ∀ z, B t z → ¬ (B b z ∨ B x z)) →
        ∃ d, am_mul Q e o d b x

theorem label_fibre_law (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    LabelFibreLaw Q e o K L := by
  intro H k T only B W
  obtain ⟨⟨x,y,hit⟩,absent⟩ := only
  have cross := thermal_trace_cross w ee kc lp hit.1 absent
  have sym : ∀ {a b}, B a b → B b a :=
    fun {_ _} h => (cross _ _).mpr (((cross _ _).mp h).elim Or.inr Or.inl)
  have eq : ∀ x y a, ap_value Q e o x y a → (B x y ↔ W a) := by
    intro r s a rs
    apply (cross r s).trans
    constructor
    · rintro (u|v)
      · obtain ⟨c,h,shift⟩ := (kc _ _ _).mp u
        obtain ⟨d,j,ad,dd,dj⟩ := shift
        have ac := ap_unique w rs h
        exact ⟨rs.1,.inl ⟨d,j,(ag_rows w am_refl ac am_refl).mpr ad,dd,dj⟩⟩
      obtain ⟨c,h,shift⟩ := (kc _ _ _).mp v
      obtain ⟨b,_,ab,_⟩ := am_star_total w rs.1
      exact ⟨rs.1,.inr ⟨c,am_star_move w ab am_refl (ap_unique w (ap_swap w rs ab) h),shift⟩⟩
    rintro ⟨_,u|⟨b,ab,v⟩⟩
    · exact .inl ((kc _ _ _).mpr ⟨a,rs,u⟩)
    exact .inr ((kc _ _ _).mpr ⟨b,ap_swap w rs ab,v⟩)
  obtain ⟨a,xy,_⟩ := ap_total w x y
  have wa := (eq x y a xy).mp hit
  have nz : ∀ c, W c → ¬ SameRow Q c o := fun c h co =>
    absent o ((eq o o c (ap_compat w (ap_zero w o) am_refl am_refl (am_rev co))).mpr h)
  have blank : ∀ r, (∀ t, ¬ B r t) ↔ SameRow Q r o := by
    intro r
    constructor
    · intro none
      rcases ro_cases w r with ro|nr
      · exact ro
      obtain ⟨t,tr⟩ := rpb_fibre w (fun h => nr ((am_is_zero w).mp h)) wa.1
      exact False.elim (none t (sym ((eq _ _ _ tr).mpr wa)))
    intro ro t h
    exact nz o ((eq r t o (ap_compat w (ap_zero w t) (am_rev ro) am_refl am_refl)).mp h) am_refl
  have independent : ∀ r s, ¬ SameRow Q r o → (¬ ∃ t, am_mul Q e o t r s) →
      (∃ z, B r z ∧ B s z) ∧ ∃ z, B r z ∧ ¬ B s z := by
    intro r s nr ind
    have live := fun h => nr ((am_is_zero w).mp h)
    obtain ⟨z,zr,zs⟩ := label_independent w live ind wa.1 wa.1
    obtain ⟨t,tr,ts⟩ := label_independent w live ind wa.1 (ap_zero w o).1
    exact ⟨⟨z,sym ((eq _ _ _ zr).mpr wa),sym ((eq _ _ _ zs).mpr wa)⟩,
      t,sym ((eq _ _ _ tr).mpr wa),fun h => nz o ((eq _ _ _ ts).mp (sym h)) am_refl⟩
  refine ⟨⟨a,wa⟩,nz,eq,blank,independent,?_⟩
  rintro b r nb ⟨t,⟨z,tz⟩,disj⟩
  have nt : ¬ SameRow Q t o := fun to' => (blank t).mpr to' z tz
  have ray : ∀ j l, ¬ SameRow Q j o → (∀ s, B j s → ¬ B l s) →
      ∃ d, am_mul Q e o d j l := by
    intro j l nj dis
    obtain ⟨d,u,v,m,uv,vj⟩ := hs_ray_split w j l
    rcases ro_cases w v with vo|nv
    · exact ⟨d,am_move w m am_refl am_refl ((rc_add_zero w vo).mp uv)⟩
    have ind : ¬ ∃ d, am_mul Q e o d j l := by
      rintro ⟨c,cj⟩
      have vanish : ∀ {a q}, am_mul Q e o a j q → ap_value Q e o v q o := by
        intro a q h
        obtain ⟨r,ar,_⟩ := am_total w (ad_axis w h) o
        have ao := am_move w ar am_refl am_refl ((am_zero w ar).mpr (.inr am_refl))
        exact ap_swap w (ap_linear w (ap_swap w vj am_star_zero) h ao) am_star_zero
      obtain ⟨r,vv,_⟩ := ap_total w v v
      have vl := ah_add_right w (vanish m) vv uv
        (an_swap w ((rc_add_zero w am_refl).mpr am_refl))
      exact nv ((ah_anisotropic w vv).mp (ap_unique w vl (vanish cj)))
    obtain ⟨s,js,ls⟩ := (independent j l nj ind).1
    exact False.elim (dis s js ls)
  obtain ⟨d,db⟩ := ray b t nb (fun s bs ts => disj s ts (.inl bs))
  obtain ⟨c,ct⟩ := ray t r nt (fun s ts rs => disj s ts (.inr rs))
  obtain ⟨i,cd,_⟩ := am_total w (ad_axis w ct) d
  obtain ⟨_,ib,_⟩ := am_total w (am_closed w cd (ad_axis w db)) b
  exact ⟨i,am_move w ib am_refl am_refl (am_assoc w cd db ib ct)⟩

#print axioms label_fibre_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
