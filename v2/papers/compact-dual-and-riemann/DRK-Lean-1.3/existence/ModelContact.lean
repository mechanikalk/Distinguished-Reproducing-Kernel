import ModelRows

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw

/-! ## ReturnReadingRecovery -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a c d h k x z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J : X → X → Prop}

/-- In the recovered geometry, these two directions determine the
entire row. Hence a row invisible from both is empty. -/
theorem rg_seen_again (g : cf_seed Q e o M) (s : co_stage Q e o)
    (trial : co_trials Q e o D) (nf : ¬ Origin Q f) (q : sx_quiet Q e f) :
    ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x := by
  have ne := ex_live_e g.1 g.2.1
  have away := (oc_axes s trial).2.2 nf q
  intro x ex fx t xt
  have se : Same Q e x o := fun k r =>
    ⟨fun h => (ex k r h).elim, fun h => (s.2.1 k h).elim⟩
  have sf : Same Q f x o := fun k r =>
    ⟨fun h => (fx k r h).elim, fun h => (s.2.1 k h).elim⟩
  exact s.2.1 t ((cf_four_separate g ne nf away se sf t).mp xt)

/-- The same D passes the positive preservation test at every target,
without imposing which label reaches the target. -/
theorem rg_saved (g : cf_seed Q e o M) (s : co_stage Q e o)
    (trial : co_trials Q e o D) (q : sx_quiet Q e f) (d : Bridge Q Q D)
    (fe : D f e) : rg_keep Q e o D := by
  obtain ⟨u,_,eu⟩ := (g.2.1.2.2 _ _ g.2.1.2.1).resolve_left (s.2.1 e)
  have old := oc_of_trials s d trial q fe eu
  intro a ra
  rcases old a ra with eq|⟨H,J,v,p,c,uv,matchAt⟩
  · exact .inl eq
  have target := (oc_target eu ra p uv matchAt).1
  obtain ⟨x,ex⟩ := p.1.1 e
  obtain ⟨w,xw⟩ := p.1.1 x
  have ea : Chain H H e a := ⟨x,ex,target x w ex xw ▸ xw⟩
  have pp := sc_double p
  have na : ¬ Origin Q a := fun t => (sc_origin pp ea).mpr t u eu
  refine .inr ⟨H,J,p,c,?_⟩
  intro z kept
  have row : SameRow Q a z := by
    apply rg_exact_row g na
    intro k ak
    obtain ⟨t,tk⟩ := pp.2.1.2.1 k
    exact kept t k ((pp.2.2 ea tk).mpr ak) tk
  exact co_distinct s ra (fun t => (row t).symm)

end

/-! ## ReturnReadingView -/
section
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A H J : X → X → Prop}

/-- A contact can be turned into the reference direction. Visibility
then extends these turns to every label. -/
theorem rg_turns (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (zero : Origin Q o) (axis : pj_axis Q e o)
    (d : Bridge Q Q D) (fe : D f e)
    (seen : ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x) :
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y := by
  have ne : e≠o := fun eq => ex_live_e sym step (eq.symm ▸ zero)
  have src (x : X) (xe : Q x e) :
      ∃ a D, Bridge Q Q D ∧ D x a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
    obtain ⟨a,A,r,xa,ea⟩ := loc _ xe
    have away : a≠o := fun eq => (r.origin xa).mpr (eq.symm ▸ zero) e xe
    exact ⟨a,A,r,xa,((axis a (co_radial axis ne ea)).resolve_left away).1⟩
  have ident : Bridge Q Q Eq := ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
    by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  intro y
  rcases lc_detect sym step src axis zero d fe (sc_refl Q) rfl y with yes|fy
  · exact yes
  rcases lc_detect sym step src axis zero ident (show e=e from rfl) (sc_refl Q) rfl y with yes|ey
  · exact yes
  exact ⟨y,Eq,ident,rfl,y,zero_axis (seen y ey fy),fun _ => Iff.rfl⟩

/-- Every contact with e invisible to f goes to a jointly invisible
row. This determines a unique input name on the reference axis. -/
theorem rg_pin (g : co_stage Q e o) (q : sx_quiet Q e f) (nf : ¬ Origin Q f)
    (seen : ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x) :
    ∃ u, ∀ z, sx_quiet Q f z → Q z e → z=u := by
  obtain ⟨M,step⟩ := g.2.2.1
  have ne := ex_live_e g.1 step
  have back := co_reverse g nf q
  have empty {x y} (fx : sx_quiet Q f x) (xe : Q x e) (xy : M x y) : Origin Q y := by
    apply seen y (((ex_contact_of g.1 step q).2 x y xy).mp xe)
    have eq := (step.1.compare nf xy step.2.1).mp (fun t rt =>
      ⟨fun h => (fx t rt h).elim,fun h => (g.2.1 t h).elim⟩)
    exact fun t rt yt => back t rt ((eq t rt).mp yt)
  obtain ⟨a,ra,ea⟩ := (step.2.2 _ _ step.2.1).resolve_left (g.2.1 e)
  obtain ⟨b,ab⟩ := step.1.total a
  have ae := g.1 _ _ ea
  have zb := empty (co_along g ne (fun h => h e ae) ra back) ae ab
  refine ⟨a,?_⟩
  intro z fz ze
  obtain ⟨y,zy⟩ := step.1.total z
  have zero := empty fz ze zy
  exact co_distinct g ra (dc_parallel_row g.1 (parallel_reverse step.1) zy ab
    (fun t => ⟨fun h => (zero t h).elim,fun h => (zb t h).elim⟩))

/-- Transport the isolated reading back to the reference itself. -/
theorem rg_column (g : co_stage Q e o) (q : sx_quiet Q e f) (nf : ¬ Origin Q f)
    (pin : ∀ z, sx_quiet Q f z → Q z e → z=u) :
    Radial Q e u ∧ Q u e ∧ sx_quiet Q f u ∧
      ∃ w, Q e w ∧ ∀ z, sx_quiet Q f z → Q z w → z=e := by
  obtain ⟨M,step⟩ := g.2.2.1
  have back := co_reverse g nf q
  obtain ⟨a,ra,ea⟩ := (step.2.2 _ _ step.2.1).resolve_left (g.2.1 e)
  obtain ⟨⟨H,J,p,ma⟩,_⟩ := (g.2.2.2.2 _ ra).resolve_left (fun eq => g.2.1 _ (eq ▸ g.1 _ _ ea))
  have fa := oc_quiet g.1 p ma back
  have ae := g.1 _ _ ea
  have au := pin a fa ae
  subst u
  obtain ⟨w,we⟩ := p.2.1.2.1 e
  refine ⟨ra,ae,fa,w,(p.2.2 ma we).mpr ae,?_⟩
  intro z fz zw
  obtain ⟨b,zb⟩ := p.1.1 z
  have ba := pin b (oc_quiet g.1 p zb fz) ((p.2.2 zb we).mp zw)
  have za : H z a := ba ▸ zb
  exact co_distinct g (.inl rfl) (sc_row (rb_shift_back p) za ma)

/-- A single pin for one transverse direction at the reference
supplies every other pin. The supplied targets only specify endpoints. -/
theorem rg_trials (g : co_stage Q e o) (q : sx_quiet Q e f)
    (d : Bridge Q Q D) (fe : D f e)
    (pin : ∀ z, sx_quiet Q f z → Q z e → z=u)
    (angles : ∀ a, Radial Q e a → a=o ∨ ∃ H J, sc_pair Q H J ∧ co_overlap Q D H ∧
      ∃ x, H e x ∧ H x a) : co_trials Q e o D := by
  obtain ⟨M,step⟩ := g.2.2.1
  have nf : ¬ Origin Q f := fun z => ex_live_e g.1 step ((d.origin fe).mp z)
  have back := co_reverse g nf q
  obtain ⟨_,_,_,w,ew,one⟩ := rg_column g q nf pin
  have all := co_propagate g nf (co_one_line g ew nf back one)
  suffices r : oc_matches Q e o w D from (oc_trials ew r).1
  intro a ra
  rcases angles a ra with eq|⟨H,J,p,c,x,ex,xa⟩
  · exact .inl eq
  obtain ⟨v,wv⟩ := p.2.1.1 w
  have xv := (p.2.2 ex wv).mp ew
  refine .inr ⟨H,J,v,p,c,wv,?_⟩
  intro z
  constructor
  · rintro ⟨sz,y,yz,yv⟩
    obtain ⟨t,vt⟩ := p.2.1.1 v
    have row := ge_touch (co_on_line g a z ⟨a,ra,fun _ => Iff.rfl⟩ (all _ sz))
      ((p.2.2 xa vt).mp xv) ((p.2.2 yz vt).mp yv)
    exact co_distinct g ra (fun i => (row i).symm)
  rintro rfl
  exact ⟨⟨f,nf,q,oc_quiet g.1 (sc_double p) ⟨x,ex,xa⟩ back⟩,x,xa,xv⟩

end

/-! ## ReturnReflexGauge -/
section
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h k m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {s g : X}
variable {q : X}

/-- Read every comparison with the same reference pair. Each
    reading uses one dilation on both reference positions. -/
def rf_gauge (Q : X → X → Prop) (e b : X) :=
  (∀ z, Radial Q e z → ev_link Q e b z b → z=e) ∧
  ∀ x y, ∃ D u v, Dilation Q D ∧ D e u ∧ D b v ∧ ev_link Q x y u v

def rf_law (Q : X → X → Prop) (e o : X) :=
  sc_base Q e o ∧ pj_axis Q e o ∧ ∃ b, rf_gauge Q e b

theorem rf_silent (g : sc_base Q e o) (ax : pj_axis Q e o) (gauge : rf_gauge Q e b)
    (qx : sx_quiet Q e x) (qy : sx_quiet Q e y) : Aligned Q x y := by
  obtain ⟨_,u,_,d,de,_,link⟩ := gauge.2 x y
  refine ev_reverse link _ (ev_quiet_test g ax) ?_ qx qy
  intro qu _
  have zero := g.2.2.1
  have rot := sc_position (sx_graph g.1 zero (sc_live g.1 g.2.2.2.1)) g.2.2.2.2.1
  have step := sc_step g.1 zero g.2.2.2.1 rot (pj_axes g ax)
  have z : Origin Q u := fun k hit =>
    (sx_reverse g.1 zero step qu (fun no => no k hit)).2 ⟨u,d.ray de,fun _ => Iff.rfl⟩
  exact total_aligned_flip ⟨_,zero_axis z,fun _ => Iff.rfl⟩

theorem rf_input (g : sc_base Q e o) (ax : pj_axis Q e o) (gauge : rf_gauge Q e b) :
    ev_input Q e o := by
  have pin : ev_unit Q e := ⟨b,gauge.1⟩
  obtain ⟨_,off⟩ := ev_outside g ax pin
  obtain ⟨f,nf,ef⟩ := ev_off g ax off
  have reach : sx_reach Q e f := fun x =>
    (g.2.2.2.2.2 x).imp id (fun q => rf_silent g ax gauge ef q)
  have s := sx_graph g.1 g.2.2.1 (sc_live g.1 g.2.2.2.1)
  have rot := sc_position s g.2.2.2.2.1
  have axes := pj_axes g ax
  obtain ⟨M,a,m,ao,oe,ae,keep⟩ := sc_step g.1 g.2.2.1 g.2.2.2.1 rot axes
  have sl : Slide Q f M := ⟨m,fun {x y} => keep f ef nf x y⟩
  obtain ⟨_,p,_⟩ := sc_spine g.1 g.2.2.1 g.2.1 s axes rot sl oe ao ae reach
  exact ⟨g,ax,ev_cover_of p,pin⟩

theorem rf_shared (h : ev_input Q e o) (gauge : rf_gauge Q e b) : ev_shared Q := by
  obtain ⟨_,st⟩ := ev_forward h
  have p := st.1.spine
  have ab : Abelian Q e _ := ev_commute p h.2.2.2
  intro M m
  obtain ⟨_,_,v,_⟩ := ev_uniform p ab m
  obtain ⟨x,mx⟩ := m.1 e
  obtain ⟨y,my⟩ := m.1 b
  obtain ⟨D,u,t,d,de,db,s⟩ := gauge.2 x y
  exact (ev_both_iff p ab m v).mpr
    (ev_sample p ab gauge.1 m v ⟨x,y,D,u,t,mx,my,d,de,db,s⟩)

theorem rf_forward (h : rf_law Q e o) : ev_input Q e o ∧ ev_shared Q := by
  obtain ⟨g,ax,_,gauge⟩ := h
  have input := rf_input g ax gauge
  exact ⟨input,rf_shared input gauge⟩

end

/-! ## ReturnCorRoots -/
section
open NativeIncidencePlane (Radial Plus Times)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h x t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {s g : X}
variable {r q : X}

/-- A consequence of the contact frame, stated on the recovered axis. -/
def cor_roots (Q : X → X → Prop) (e f : X) :=
  ∀ x, Radial Q e x → ∃ t, Times Q e f t t x

theorem cor_full (h : rf_law Q e o) (s : Start Q e f o) : cor_roots Q e f :=
  (ev_square_iff s.1.spine (cx_ab s)).mp (rf_forward h).2

theorem cor_sign (h : cor_roots Q e f) (s : Start Q e f o) (ax : Adjoint Q e f x x) :
    SquareValue Q e f x ∨ ∃ b, Plus Q e f x b o ∧ SquareValue Q e f b := by
  obtain ⟨_,yy⟩ := h x ax.1
  exact script_sign_fixed_root s.1.spine (cx_ab s) yy ax

theorem cor_sqrt (h : cor_roots Q e f) (s : Start Q e f o) (p : SquareValue Q e f a) :
    ∃ r, SquareValue Q e f r ∧ Times Q e f r r a := by
  have g := s.1.spine
  obtain ⟨_,yy⟩ := h a (norm_square_fixed g p).1
  rcases cor_sign h s (sy_fixed g (cx_ab s) p yy) with q|⟨r,neg,q⟩
  · exact ⟨_,q,yy⟩
  exact ⟨_,q,cx_negative_mul g neg neg yy⟩

end

/-! ## ReturnReflexEquivalence -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o b d h m x y z v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign

/-- Every calibrated pair can serve as the single reference. -/
theorem rf_any (h : ev_input Q e o) (shared : ev_shared Q)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e) : rf_gauge Q e b := by
  obtain ⟨f,st⟩ := ev_forward h
  have p := st.1.spine
  have ab : Abelian Q e f := ev_commute p h.2.2.2
  obtain ⟨_,base⟩ := ev_total_area p ab e b
  refine ⟨cal,?_⟩
  intro x y
  obtain ⟨_,target⟩ := ev_total_area p ab x y
  obtain ⟨_,ra,quot,_⟩ := p.divide_right (ev_factor p base)
    (ev_live_area p ab cal base) (ev_factor p target)
  obtain ⟨_,m,v⟩ := ev_range p ab ra
  obtain ⟨_,mi⟩ := m.1 e
  obtain ⟨_,mj⟩ := m.1 f
  obtain ⟨_,mb⟩ := m.1 b
  obtain ⟨_,d,effect⟩ := shared _ m
  obtain ⟨_,de⟩ := d.total e
  obtain ⟨_,db⟩ := d.total b
  have ar := (ev_measure_iff p ab m mi mj).mp v
  have out := ev_area_map p ab m mi mj ar mi mb base (ab quot)
  exact ⟨_,_,_,d,de,db,ev_trans ((ev_area p ab target out).mpr rfl) (effect mi mb de db)⟩

end

/-! ## ReturnReflexRead -/
section
open NativeIncidencePlane (Radial Grid)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k m x y z w u v t : X}
open NativeIncidenceDiagram (Area)
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {s n g : X}

theorem rf_separate (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (same : ∀ k, ev_link Q x k y k) : SameRow Q x y := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨a,b,gx⟩ := p.cover x
  obtain ⟨c,d,gy⟩ := p.cover y
  have read {i j u : X} (g : Grid Q e f i j u) : Area Q e f u f i :=
    ⟨_,_,_,_,_,_,g,p.incidence.mark p.origin,p.unit_right g.1,
      p.times_zero_right g.2.1,op.commute p.origin (op.plus_zero g.1 p.origin)⟩
  have ac := (ev_area p ab (read gx) (read gy)).mp (same f)
  subst c
  obtain ⟨_,n,_,rn,_,hn⟩ := id anc
  obtain ⟨k,gk⟩ := p.incidence.make p.moves rn (show Radial Q e e from .inl rfl)
  obtain ⟨_,s⟩ := op.sum_exists p.origin gx.1 gx.2.1
  have first := (area_sum_columns p anc gx gk hn _).mpr s
  have second := ((ev_path p).mp (same k)).area p ab first
  have eq := op.cancel p.origin s ((area_sum_columns p anc gy gk hn _).mp second)
  subst d
  exact p.labels gx gy

/-- The pointwise readout of an arbitrary permitted change is
    precisely the dilation giving its measured factor. -/
theorem rf_reproduce_iff (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (m : ev_pull Q M) (v : ev_measure Q M e a) :
    rf_reproduce Q M w z ↔ ProjectiveScale Q e a w z := by
  obtain ⟨D,d,de,all⟩ := v
  apply Iff.trans _ (ev_scale_iff p d de)
  constructor
  · intro h
    obtain ⟨b,db⟩ := d.total w
    obtain ⟨_,mw⟩ := m.1 w
    refine ⟨b,db,rf_separate p anc ab ?_⟩
    intro k
    obtain ⟨_,mk⟩ := m.1 k
    exact ev_reverse (ev_trans (h mw mk) (all mw mk db rfl))
  rintro ⟨_,dw,bz⟩ k i j mi mj
  exact ev_reverse (ev_trans (all mi mj dw rfl) (ev_rows bz (fun _ => Iff.rfl)))

theorem rf_unit (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (m : ev_pull Q M) : rf_reproduce Q M e z ↔ ev_measure Q M e z := by
  obtain ⟨a,ra,v,uniq⟩ := ev_uniform p ab m
  constructor
  · intro u
    have sc := (rf_reproduce_iff p anc ab m v).mp u
    obtain ⟨_,_,t,d,de,dt,row⟩ := sc
    have eq := (p.aligned_axis z).mp ⟨t,d.ray dt,row⟩
    have s := pj_same p (ev_radial p ra) (show ProjectiveScale Q e a e z from
      ⟨ra,_,_,d,de,dt,row⟩)
    exact (p.incidence.coords p.moves (p.row_zero ra) (p.row_zero eq) s).1 ▸ v
  intro h
  exact (rf_reproduce_iff p anc ab m h).mpr (ev_radial p (uniq _ h ▸ ra))

end

/-! ## ReturnReflexContact -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o h i k m x y w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}
variable {A : X → X → X → X → Prop} {q : X}

/-- An incidence leaves no comparison distinguishable from the diagonal.
    All transformed pairs are tested. No input is singled out. -/
def rf_silent_image (Q M : X → X → Prop) :=
  ∀ {w k u v}, M w u → M k v → ev_link Q u v w w

def rf_exact (Q : X → X → Prop) (A : X → X → X → X → Prop) :=
  (∀ y w, rf_axis Q (fun x u => A x y w u) w) ∧
  (∀ {x y w k u v}, A x y w u → A y x k v → Q w v → Q u k) ∧
  ∀ x y, Q x y → rf_silent_image Q (A x y)

theorem rf_null (Q : X → X → Prop) (ho : Origin Q o) (k w : X) :
    ev_link Q o k w w := by
  apply ev_trans _ (ev_flat Q k w)
  intro U h
  refine h.1 o k k ?_
  intro i q t rt
  exact ⟨fun hit => (ho _ hit).elim,fun hit => (q _ rt hit).elim⟩

/-- Test the image of x against all stationary probes by carrying
    those probes through the same change. -/
theorem rf_stationary (p : Spine Q e f o) (ab : Abelian Q e f)
    (axis : ∀ y w, rf_axis Q (fun i v => A i y w v) w)
    (mx : A x y x u) (mk : A x y k v) : ev_link Q u k u v := by
  obtain ⟨_,ra,ax⟩ := rf_affine p (axis y x)
  obtain ⟨_,sx,add⟩ := ax mx
  obtain ⟨_,plus⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) ra
  have su := add_scaled p sx add ((p.incidence.projective_plus p.moves _ _ _).mpr plus)
  obtain ⟨_,base⟩ := ev_total_area p ab x k
  have other := area_shear_second p ab base
    ((ev_column p).mp (rf_offset p (axis y k) mk))
  obtain ⟨_,prod⟩ := p.product su.1 (ev_factor p base)
  have sz := ev_scaled_axis p prod
  exact (ev_area p ab (area_scale_first p base su sz)
    (area_scale_first p other su sz)).mpr rfl

theorem rf_vanish (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (axis : ∀ y w, rf_axis Q (fun i v => A i y w v) w)
    (silent : rf_silent_image Q (A x y)) (mx : A x y x u) : Origin Q u := by
  have row : SameRow Q u o := by
    apply rf_separate p anc ab
    intro k
    obtain ⟨_,mk⟩ := (axis y k).1 x
    exact ev_trans (rf_stationary p ab axis mx mk)
      (ev_trans (silent mx mk) (ev_reverse (rf_null Q p.origin k x)))
  exact fun k h => p.origin k ((row k).mp h)

theorem rf_rule_of (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (h : rf_exact Q A) : rf_rule Q A := by
  refine ⟨h.1,?_,h.2.1⟩
  intro x y hit
  obtain ⟨u,m⟩ := (h.1 y x).1 x
  exact ⟨u,m,rf_vanish p anc ab h.1 (h.2.2 x y hit) m⟩

end

/-! ## ReturnPureAction -/
section
open NativeIncidencePlane (Plus Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open NativeIncidenceDiagram (Area)
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {s g : X}
variable {A : X → X → X → X → Prop} {r : X}

/-- The compact response is the sum of the unit and the recovered pairing. -/
def pure_act_form (Q : X → X → Prop) (e x y z : X) :=
  ∃ a, Projective.pairing Q e x y a ∧ Projective.plus Q e e a z

theorem pure_act_form_value (p : Spine Q e f o) (x y : X) :
    ∃ a, pure_act_form Q e x y a := by
  obtain ⟨_,r,i,_⟩ := pair_value p x y
  obtain ⟨_,j⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) r
  exact ⟨_,_,i,(p.incidence.projective_plus p.moves _ _ _).mpr j⟩

theorem pure_act_factor (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) (mi : A x y e i) (mj : A x y f j)
    (form : pure_act_form Q e x y t) : Area Q e f i j t := by
  obtain ⟨h,xy,plus⟩ := form
  rcases ev_origin p x with ox|nx
  · have eq := p.pin ox
    subst x
    have zero := pair_unique p xy (origin_pair p y)
    subst h
    have op := Seed.moves p.incidence p.moves
    have one := op.single p.origin ((p.incidence.projective_plus p.moves _ _ _).mp plus)
      (op.plus_zero (.inl rfl) p.origin)
    subst t
    exact ((ev_path p).mp (ev_rows ((r.1 y e).2.1 p.origin mi)
      ((r.1 y f).2.1 p.origin mj))).area p ab (unit_area p)
  obtain ⟨k,z,base,nz⟩ := rf_witness p anc nx
  obtain ⟨u,mx⟩ := rf_take r x y x
  obtain ⟨v,mk⟩ := rf_take r x y k
  obtain ⟨_,_,xy',sx,ax⟩ := (deflect_iff p).mp (rf_force p anc r mx)
  obtain ⟨_,_,_,sk,ak⟩ := (deflect_iff p).mp (rf_force p anc r mk)
  have lift := area_shear_second p ab base ⟨_,_,sk,ak⟩
  have scale := add_scaled p sx ax (pair_unique p xy xy' ▸ plus)
  obtain ⟨_,s⟩ := p.product scale.1 (ev_factor p base)
  have a := area_scale_first p lift scale (ev_scaled_axis p s)
  obtain ⟨_,old⟩ := ev_total_area p ab i j
  obtain ⟨_,l⟩ := p.product (ev_factor p base) (ev_factor p old)
  have b := ev_area_map p ab (rf_map p anc r x y) mi mj old mx mk base l
  have eq := p.cancel_right nz (ab l) (area_single p a b ▸ s)
  exact eq ▸ old

theorem pure_act_readout (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) :
    ev_measure Q (A x y) e z ↔ pure_act_form Q e x y z := by
  obtain ⟨_,mi⟩ := rf_take r x y e
  obtain ⟨_,mj⟩ := rf_take r x y f
  apply (ev_measure_iff p ab (rf_map p anc r x y) mi mj).trans
  refine ⟨fun ar => ?_,pure_act_factor p anc ab r mi mj⟩
  obtain ⟨_,form⟩ := pure_act_form_value p x y
  exact area_single p (pure_act_factor p anc ab r mi mj form) ar ▸ form

theorem pure_act_contact_level (p : Spine Q e f o) (anc : Anchor Q e)
    (h : pure_act_form Q e x y a) : Q x y ↔ a = o := by
  obtain ⟨_,j,u⟩ := h
  have s := (p.incidence.projective_plus p.moves _ _ _).mp u
  refine (pair_hit p j).trans ((anchor_edge p.incidence p.moves anc j.1).trans ?_)
  exact ⟨fun ⟨_,g,k⟩ => (p.incidence.single p.moves s k).trans (p.pin g),
    fun eq => ⟨o,p.origin,eq ▸ s⟩⟩

theorem pure_contact (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) : Q x y ↔ rf_silent_image Q (A x y) := by
  have m := rf_map p anc r x y
  obtain ⟨d,_,val,_⟩ := ev_uniform p ab m
  have eq := pure_act_contact_level p anc ((pure_act_readout p anc ab r).mp val)
  apply eq.trans
  constructor
  · intro z w k u v mw mk
    subst d
    obtain ⟨_,d,de,act⟩ := val
    obtain ⟨_,dw⟩ := d.total w
    have sc := (ev_scale_iff p d de).mp (show ev_apply Q _ w _ from
      ⟨_,dw,fun _ => Iff.rfl⟩)
    have zero := pj_zero p p.origin sc
    exact ev_trans (act mw mk dw rfl) (rf_null Q (zero.symm ▸ p.origin) k w)
  intro silent
  have rep : rf_reproduce Q (A x y) e o := by
    intro k u v me mk
    exact ev_trans (rf_null Q p.origin k e) (ev_reverse (silent me mk))
  obtain ⟨_,_,_,uniq⟩ := ev_uniform p ab m
  exact (uniq _ val).trans (uniq _ ((rf_unit p anc ab m).mp rep)).symm

theorem pure_exact (s : Start Q e f o) : rf_exact Q (Deflect Q e) := by
  have p := s.1.spine
  have r := rf_example p s.from_contact
  exact ⟨r.1,r.2.2,fun _ _ => (pure_contact p s.from_contact (cx_ab s) r).mp⟩

/-- Scaling by the observed response admits a pullback on all probes.
    Its adjoint supplies the probe to pass to the original map. -/
theorem pure_act_pull (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) (x y : X) : ev_pull Q (rf_action Q A x y) := by
  have m := rf_map p anc r x y
  obtain ⟨a,ra,val,_⟩ := ev_uniform p ab m
  constructor
  · intro w
    obtain ⟨u,i⟩ := m.1 w
    obtain ⟨_,l⟩ := scale_full p ra u
    exact ⟨_,_,i,(rf_reproduce_iff p anc ab m val).mpr l⟩
  intro k
  obtain ⟨_,adj⟩ := adjoint_exists p ra
  obtain ⟨j,sj⟩ := scale_full p adj.1 k
  obtain ⟨l,h⟩ := m.2 j
  refine ⟨l,?_⟩
  rintro w z ⟨u,mw,g⟩
  have sc := (rf_reproduce_iff p anc ab m val).mp g
  obtain ⟨_,r₀,uk,_⟩ := pair_value p u k
  obtain ⟨_,ac⟩ := p.product ra r₀
  have uj := ev_scale_right p sj (adj.reverse p) uk (ab ac)
  have zk := scale_pairing_left p sc uk ac
  have same := (probe_equal p uj zk).mpr rfl
  exact fun D d => (h mw D d).trans (same D d)

/-- The area factor is multiplied once by the response on each axis. -/
theorem pure_act_cube (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) (h : pure_act_form Q e x y a)
    (aa : Times Q e f a a b) (ab' : Times Q e f a b c) :
    rf_value Q A e x y c := by
  have m := rf_map p anc r x y
  have val := (pure_act_readout p anc ab r).mpr h
  obtain ⟨i,mi⟩ := m.1 e
  obtain ⟨j,mj⟩ := m.1 f
  obtain ⟨u,si⟩ := scale_full p (product_axes aa).1 i
  obtain ⟨v,sj⟩ := scale_full p (product_axes aa).1 j
  have ai : rf_action Q A x y e u := ⟨i,mi,(rf_reproduce_iff p anc ab m val).mpr si⟩
  have aj : rf_action Q A x y f v := ⟨j,mj,(rf_reproduce_iff p anc ab m val).mpr sj⟩
  have ar := pure_act_factor p anc ab r mi mj h
  have sq := area_scale_first p ar si (ev_scaled_axis p aa)
  have cu := area_scale_second p ab sq sj (ev_scaled_axis p ab')
  have pull := pure_act_pull p anc ab r x y
  intro k i j mi mj
  exact (rf_unit p anc ab pull).mpr ((ev_measure_iff p ab pull ai aj).mpr cu) mi mj

theorem pure_act_value (s : Start Q e f o) (x y : X) :
    AxisValue Q e (rf_value Q (Deflect Q e) e x y) := by
  have p := s.1.spine
  have anc := s.from_contact
  have ab : Abelian Q e f := cx_ab s
  have m := pure_act_pull p anc ab (rf_example p anc) x y
  unfold rf_value
  obtain ⟨a,ra,v,uniq⟩ := ev_uniform p ab m
  exact ⟨a,ra,(rf_unit p anc ab m).mpr v,fun _ k => uniq _ ((rf_unit p anc ab m).mp k)⟩

/-- Direct polynomial description of the compact value. -/
theorem pure_act_formula (s : Start Q e f o) :
    rf_value Q (Deflect Q e) e x y z ↔
      ∃ t a b, Projective.pairing Q e x y t ∧ Plus Q e f e t a ∧
        Times Q e f a a b ∧ Times Q e f a b z := by
  have p := s.1.spine
  have anc := s.from_contact
  constructor
  · intro val
    obtain ⟨a,t,xy,u⟩ := pure_act_form_value p x y
    have plus := (p.incidence.projective_plus p.moves _ _ _).mp u
    obtain ⟨b,aa⟩ := p.product plus.1 plus.1
    obtain ⟨c,ab⟩ := p.product plus.1 (product_axis aa)
    obtain ⟨_,_,_,uniq⟩ := pure_act_value s x y
    have eq := (uniq _ (pure_act_cube p anc (cx_ab s) (rf_example p anc) ⟨_,xy,u⟩ aa ab)).trans (uniq _ val).symm
    exact ⟨t,a,b,xy,plus,aa,eq ▸ ab⟩
  rintro ⟨_,_,_,xy,plus,aa,ab⟩
  exact pure_act_cube p anc (cx_ab s) (rf_example p anc) ⟨_,xy,(p.incidence.projective_plus p.moves _ _ _).mpr plus⟩ aa ab

end

/-! ## ReturnReflexReverse -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o b d h m z v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}

theorem rf_inverse_iff (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (m : ev_pull Q M) : rf_inverse Q M e z ↔ ev_undo Q M e z := by
  obtain ⟨d,_,v,uniq⟩ := ev_uniform p ab m
  apply Iff.trans _ (ev_undo_iff p ab m v).symm
  apply Iff.trans _ (reverse_at p)
  constructor
  · rintro (⟨oz,h⟩|h)
    · exact .inl ⟨uniq z ((rf_unit p anc ab m).mp h) ▸ oz,oz⟩
    have sc := (rf_reproduce_iff p anc ab m v).mp h
    refine .inr ⟨sc,?_⟩
    obtain ⟨_,_,b,dil,_,zb,row⟩ := sc
    exact (p.aligned_axis z).mp (total_aligned_flip ⟨b,dil.ray zb,row⟩)
  rintro (⟨od,oz⟩|⟨sc,_⟩)
  · have eq := (p.pin od).trans (p.pin oz).symm
    exact .inl ⟨oz,(rf_unit p anc ab m).mpr (eq ▸ v)⟩
  exact .inr ((rf_reproduce_iff p anc ab m v).mpr sc)

end

/-! ## ReturnPurePartner -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a c h m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {s g : X}
variable {A : X → X → X → X → Prop} {r : X}

theorem pure_act_inverse (s : Start Q e f o) (val : rf_value Q (Deflect Q e) e x y c) :
    rf_inverse Q (rf_action Q (Deflect Q e) x y) e z ↔ NativeIncidencePlane.Reciprocal Q e f c z := by
  have p := s.1.spine
  have anc := s.from_contact
  have m := pure_act_pull p anc (cx_ab s) (rf_example p anc) x y
  exact (rf_inverse_iff p anc (cx_ab s) m).trans
    (ev_undo_iff p (cx_ab s) m ((rf_unit p anc (cx_ab s) m).mp val))

/-- With the same incidence and unit, every exact action yields the
    same two readings. The witnesses of the action need not be unique. -/
theorem pure_act_agrees (s : Start Q e f o) (g : rf_exact Q A) :
    Agree (rf_value Q A e) (rf_value Q (Deflect Q e) e) ∧
    Agree (rf_partner Q A e) (rf_partner Q (Deflect Q e) e) := by
  have p := s.1.spine
  have anc := s.from_contact
  have ab : Abelian Q e f := cx_ab s
  have r := rf_rule_of p anc ab g
  have values : Agree (rf_value Q A e) (rf_value Q (Deflect Q e) e) := by
    intro x y z
    obtain ⟨v,_,val,uniq⟩ := pure_act_value s x y
    obtain ⟨_,_,_,xy,plus,aa,ac⟩ := (pure_act_formula s).mp val
    have a : rf_value Q A e x y v :=
      pure_act_cube p anc ab r ⟨_,xy,(p.incidence.projective_plus p.moves _ _ _).mpr plus⟩ aa ac
    have m := pure_act_pull p anc ab r x y
    obtain ⟨_,_,_,u⟩ := ev_uniform p ab m
    constructor
    · intro h
      have eq := (u _ ((rf_unit p anc ab m).mp h)).trans (u _ ((rf_unit p anc ab m).mp a)).symm
      subst z
      exact @val
    intro h
    have eq := uniq _ h
    subst z
    exact @a
  refine ⟨values,?_⟩
  intro x y z
  apply exists_congr
  intro t
  have cycle := (rf_cycle_iff p anc r (x:=x) (t:=t)).trans
    (rf_cycle_iff p anc (rf_example p anc)).symm
  obtain ⟨c,_,val,_⟩ := pure_act_value s t y
  have m := pure_act_pull p anc ab r t y
  have measure := (rf_unit p anc ab m).mp ((values t y c).mpr val)
  have inv := (rf_inverse_iff p anc ab m (z:=z)).trans
    ((ev_undo_iff p ab m measure).trans (pure_act_inverse s val).symm)
  exact ⟨fun h => ⟨cycle.mp h.1,inv.mp h.2⟩,fun h => ⟨cycle.mpr h.1,inv.mpr h.2⟩⟩

end

/-! ## ReturnReflexSolution -/
section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e x y t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {L : X → X → X → Prop}
variable {A : X → X → X → X → Prop}

def rf_other (Q : X → X → Prop) (A : X → X → X → X → Prop) (x y : X) :=
  ∃ t, rf_cycle Q A y t ∧ Q x t

/-- Allow aliases of a row and either polarity. Both readings and
    the change of polarity use the very same response family. -/
def rf_solution (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  DistinctAxis Q e ∧
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E O : Y)
    (A : Y → Y → Y → Y → Prop),
    (Bridge Q R G ∨ Bridge Q (rf_other R A) G) ∧ G e E ∧ rf_law R E O ∧ rf_exact R A ∧
    ir_carry G K (rf_value R A E) ∧ ir_carry G L (rf_partner R A E)

end

/-! ## ReturnUnitBase -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a h k x y z : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}
variable {G : X → X → Prop}

/-- The transverse turn still passes all radial trials. No trials
are required of the other simultaneous actions. -/
def uc_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
  (∀ x, Radial Q e x → ¬ M x x) ∧ co_turns Q e o

theorem uc_stage (g : uc_base Q e o G) : co_stage Q e o :=
  mt_stage g.1 g.2.1 (g.2.2.1 e (.inl rfl)) g.2.2.2

theorem uc_initial (g : uc_base Q e o G) : ct_axis Q e o :=
  mt_initial g.1 g.2.1 (g.2.2.1 e (.inl rfl)) g.2.2.2

theorem uc_step (g : uc_base Q e o G) : tr_step Q e o G :=
  gr_step g.1 g.2.1 (uc_initial g) g.2.2.2.1 g.2.2.1

theorem uc_angles (g : uc_base Q e o G) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z := by
  obtain ⟨_,_,_,_,_,test⟩ := g.2.2.2.2
  obtain ⟨_,_,r,se,ek,pin⟩ := co_ref test (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
  exact co_one_time (uc_stage g) r se ek pin

theorem uc_away (g : uc_base Q e o G) (nx : ¬ Origin Q x) (q : sx_quiet Q e x) :
    ¬ Aligned Q e x := by
  have stage := uc_stage g
  have zero := stage.2.1
  have h := sx_graph g.1 zero (ex_live_e g.1 g.2.1)
  exact fun a => tr_away ((h.origin _).mp zero) (co_axes stage)
    (fun k => tr_self g.1 zero (uc_step g) ((sc_transfer h).mpr k))
    (fun z => nx ((h.origin _).mpr z)) ((sc_transfer h).mp q) ((aligned_change h _ _).mp a)

theorem uc_next (g : uc_base Q e o G) (ny : ¬ Origin Q y) (ey : Aligned Q e y)
    (yx : sx_quiet Q y x) : sx_quiet Q e x := by
  have stage := uc_stage g
  have zero := stage.2.1
  have s := sx_graph g.1 zero (ex_live_e g.1 g.2.1)
  exact (sc_transfer s).mpr ((ev_axis_quiet (co_axes stage)
    ((s.origin _).mp zero) ((aligned_change s _ _).mp ey)
    (fun z => ny ((s.origin _).mpr z)) x).mp ((sc_transfer s).mp yx))

end

/-! ## ReturnFrameShift -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a d h k x y z u t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}

/-- At the reference, distinct marks already rule out a fixed point. -/
theorem cf_moved (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turns : co_turns Q e o) (ne : e≠o) : ¬ M e e := by
  intro ee
  obtain ⟨_,_,_,_,_,trial⟩ := turns.2
  have pin := ((co_axis trial _ (.inl rfl)).resolve_left ne).2
  have row := dc_parallel_row sym (parallel_reverse step.1) ee step.2.1 (fun _ => Iff.rfl)
  exact ne (pin o row).symm

/-- The line joining a putative fixed axial point to the source of
a surviving transverse comparison cannot be transverse itself.
Its projection and the preserved transverse projection then force
that source to have a stationary row, contradicting the displacement. -/
theorem cf_unfrozen (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turns : co_turns Q e o) (ne : e≠o) (et : sx_quiet Q e t)
    (fu : M f u) (ft : Q f t) (ut : Q u t) :
    ∀ x, Radial Q e x → ¬ M x x := by
  have start := cf_moved sym step turns ne
  have st := mt_stage sym step start turns
  have zero := st.2.1
  have live := ex_live_e sym step
  have s := sx_graph sym zero live
  have ho := (s.origin _).mp zero
  have le := fun z => live ((s.origin _).mpr z)
  have nt : ¬ Origin Q t := fun z => z _ (sym _ _ ft)
  have lt := fun z => nt ((s.origin _).mpr z)
  have qt := (sc_transfer s).mp et
  have ax := co_axes st
  have rot := gr_orient s turns.1
  have ret := tr_layers s (mt_initial sym step start turns).1
  have self : ¬ sx_quiet (Links (sx_edges Q e o)) e e :=
    fun q => zero e (((ex_contact_of sym step et).2 _ _ step.2.1).mpr ((sc_transfer s).mpr q))
  have p := parallel_under s step.1
  have low := (s _ _).mp ft
  have high := (s _ _).mp ut
  intro x rx xx
  obtain ⟨k,nk,h⟩ := tr_join_line ho le ax rot p step.2.1 lt qt x f
  have hit := (co_resolve st k).resolve_right (by
    intro quiet
    have op := tr_local ho le ax rot ret self lt le (sc_reverse ho ax rot lt qt)
      ((sc_transfer s).mp quiet)
    have same := (cm_partner_same (sc_orbit ho ax rot lt nk op) x f).mp h
    have xt := (s _ _).mpr ((same t (.inl rfl)).mpr low)
    exact co_along st live (fun z => z _ xt) rx (co_reverse st nt et) t (.inl rfl) xt)
  obtain ⟨a,ra,ka⟩ := hit
  have test := tr_detect ho le ax rot ret self lt qt nk
    ⟨_,(s.radial _ _).mp ra,(s _ _).mp ka⟩
  have sk := link (flip h) ((p.compare nk xx fu).mp h)
  obtain ⟨_,move,mf⟩ := rl_translate ho le ax rot p step.2.1 f
  have row := detects_row test (fun _ _ => links_swap) ho lt nk move mf
    (rb_shift_meet (fun _ _ => links_swap) low high) sk
  exact tr_fixed ho le ax rot ret self p step.2.1 lt qt low fu row

/-- One contact at the chosen transverse point controls every axial start. -/
theorem cf_local (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turns : co_turns Q e o) (ne : e≠o) (ef : sx_quiet Q e f)
    (d : Bridge Q Q D) (fe : D f e) :
    (∀ x, Radial Q e x → ¬ M x x) ↔ ∃ u t, M f u ∧ Radial Q f t ∧ Q f t ∧ Q u t := by
  have st := mt_stage sym step (cf_moved sym step turns ne) turns
  have live := ex_live_e sym step
  have nf : ¬ Origin Q f := fun z => live ((d.origin fe).mp z)
  constructor
  · intro free
    have g : uc_base Q e o M := ⟨sym,step,free,turns⟩
    obtain ⟨a,ra,ea⟩ := (co_resolve st e).resolve_right (tr_self sym st.2.1 (uc_step g))
    obtain ⟨t,ta,_,rt⟩ := d.flip.ray fe ra
    have ft := (d.edge fe ta).mpr ea
    obtain ⟨u,fu⟩ := step.1.total f
    have sl := gr_turn_slides sym st.2.1 (uc_step g) turns.1 (co_axes st) (uc_initial g).1 nf ef
    exact ⟨u,t,fu,rt,ft,(sl.along fu t rt).mp ft⟩
  rintro ⟨u,t,fu,rt,ft,ut⟩
  exact cf_unfrozen sym step turns ne (co_along st nf (fun z => z _ (sym _ _ ft)) rt ef)
    fu ft ut

end

/-! ## ReturnFrameSign -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A H J P T U : X → X → Prop} {S : X → Prop}

/-- Replacing incidence by a pointwise equivalent predicate transports
the same step, trial bridges, walks and isolating columns. -/
theorem cf_move_turns (r : Equivalent Q P) (t : co_turns Q e o) : co_turns P e o := by
  obtain ⟨turn,f,D,q,d,fe,trial⟩ := t
  refine ⟨?_,f,D,(po_move_quiet r).mp q,po_move_bridge r d,fe,?_⟩
  · intro x
    obtain ⟨y,A,h,xy,ey⟩ := turn x
    exact ⟨y,A,po_move_bridge r h,xy,(aligned_change r _ _).mp ey⟩
  intro a ra
  rcases trial a ((r.radial _ _).mpr ra) with eq|⟨H,J,S,k,h,w,sa,ak,pin,c⟩
  · exact .inl eq
  obtain ⟨T,b,eq⟩ := po_move_walk r w
  obtain ⟨x,y,z,u,l,v,yu,zu⟩ := c
  exact .inr ⟨H,J,T,k,po_move_pair r h,b,(eq _).mp sa,(r _ _).mp ak,
    fun i bi ik => pin i ((eq i).mpr bi) ((r _ _).mpr ik),x,y,z,u,l,v,(r _ _).mp yu,(r _ _).mp zu⟩

theorem cf_move_step (r : Equivalent Q P) (s : ex_shift Q e o M) :
    ex_shift P e o M := by
  refine ⟨parallel_under r s.1,s.2.1,?_⟩
  intro x y xy
  exact (s.2.2 _ _ xy).imp (r _ _).mp fun ⟨a,ra,ya⟩ => ⟨a,(r.radial _ _).mp ra,(r _ _).mp ya⟩

theorem cf_move_base (r : Equivalent Q P) (h : uc_base Q e o M) : uc_base P e o M :=
  ⟨fun _ _ p => (r _ _).mp (h.1 _ _ ((r _ _).mpr p)),cf_move_step r h.2.1,
    fun _ rx => h.2.2.1 _ ((r.radial _ _).mpr rx),cf_move_turns r h.2.2.2⟩

theorem cf_of_base (h : uc_base Q e o M) : cf_seed Q e o M :=
  cf_seed_of h.1 h.2.1 (uc_stage h).2.1 h.2.2.2

/-- At a calibrated reference, the old displacement is the translation
defined by the recovered addition. -/
theorem cf_translation (h : uc_base Q e o M) (xy : M x y) (xz : IntrinsicSum Q e x z) :
    SameRow Q y z := by
  have g := cf_of_base h
  have law := cf_addition g
  have live := ex_live_e h.1 h.2.1
  obtain ⟨p,oe,_⟩ := cf_translate g live
  obtain ⟨_,_,⟨f,u,v,q,uv,uf,vf⟩,_⟩ := uc_step h
  obtain ⟨w,wv⟩ := p.onto v
  have nf : ¬ Origin Q f := fun z => z _ (h.1 _ _ uf)
  have quiet := co_reverse (uc_stage h) nf q
  have zero : Same Q f o e :=
    fun t rt => ⟨fun a => (law.origin t a).elim,fun a => (quiet t rt a).elim⟩
  have wf := (law.reversible.compatible nf zero ident
    (law.reversible.zero law.origin w).1 wv f (.inl rfl)).mpr vf
  exact cf_rigid_contact g h.2.1.1 p h.2.1.2.1 oe uv wv uf wf xy xz

theorem cf_calibrated (h : uc_base Q e o M) : po_flip Q o e e := by
  have g := cf_of_base h
  obtain ⟨a,ea⟩ := (cf_neg_parallel g).1.total e
  obtain ⟨z,az⟩ := h.2.1.1.total a
  have row := cf_translation h az ea
  have ae := (h.2.1.2.2 _ _ az).resolve_right
    (fun ⟨t,_,zt⟩ => (cf_empty g).1 _ ((row _).mp zt))
  exact ⟨a,ea,h.1 _ _ ae⟩

/-- An involutive line symmetry either fixes all rows or realizes
the derived additive inverse on all rows. -/
theorem cf_sign (g : cf_seed Q e o M) (d : sc_pair Q D U)
    (sq : ∀ x y z, D x y → D y z → SameRow Q x z) :
    (∀ {x y}, D x y → SameRow Q x y) ∨
    (∀ {x y}, D x y → po_neg Q o x y) := by
  have law := cf_addition g
  have live := ex_live_e g.1 g.2.1
  obtain ⟨p,oo⟩ := cf_pair g d
  obtain ⟨a,ea⟩ := p.total e
  obtain ⟨b,ab⟩ := p.total a
  have be : b=e := ((g.2.2.1.2 e (.inl rfl)).resolve_left
    (fun eq => live (eq.symm ▸ law.origin))).2 b (sq _ _ _ ea ab)
  subst b
  obtain ⟨s,t⟩ := law.reversible.total e a
  rcases (cf_classify g s).2 with eq|⟨k,sk⟩
  · subst s
    right
    intro x y xy
    obtain ⟨z,xz⟩ := (cf_neg_parallel g).1.total x
    obtain ⟨k,ek⟩ := ((cf_classify g e).2).resolve_left (fun eq => live (eq.symm ▸ law.origin))
    have same := cf_rigid_contact g p (cf_neg_parallel g).1 oo (cf_neg_parallel g).2
      ea (show po_neg Q o e a from t) ek ek xy xz
    obtain ⟨w,xw⟩ := law.reversible.total x y
    have wz : Origin Q w := by
      intro i wi
      have ni : ¬ Origin Q i := fun h => h _ (g.1 _ _ wi)
      have row := law.reversible.compatible ni ident (fun j _ => same j) xw xz
      exact law.origin i ((row i (.inl rfl)).mp wi)
    exact ((cf_empty g).2 w |>.mp wz) ▸ xw
  obtain ⟨u,su⟩ := p.total s
  have row := law.comm t (cf_linear g d ea ab su t)
  exact .inl fun xy => cf_centred g p oo (fun z => z k sk) su row xy

end

/-! ## ReturnUnitChart -/
section
open NativeIncidencePlane (Origin Radial Times)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M N : X → X → Prop}
variable {A B G H J T U : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Moving one layer exchanges perpendicular and reference directions.
Factor the action at the same time without introducing a counter. -/
theorem uc_factor (g : uc_base Q e o G) {W : (X → X → Prop) → X → X → Prop}
    (run : sc_run Q e S W) (sa : S a) (na : ¬ Origin Q a) (ea : Aligned Q e a)
    (m : sc_pair Q M N) : sc_factor Q M (W M) := by
  have h := run (fun A B =>
    ((∀ x, A x → sx_quiet Q e x) ∧ sc_factor Q M (Chain (B M) M)) ∨
    ((∀ x, A x → Aligned Q e x) ∧ sc_factor Q M (B M)))
    (.inl ⟨fun _ a => a,M,N,m,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩)
    (by
      rintro A B (⟨one,sq⟩|⟨two,sq⟩)
      · refine .inr ⟨?_,sq⟩
        rintro x ⟨y,ny,ay,yx⟩
        exact uc_angles g x ⟨y,ny,one _ ay,yx⟩
      refine .inl ⟨?_,sc_extend m sq⟩
      rintro x ⟨y,ny,ay,yx⟩
      exact uc_next g ny (two _ ay) yx)
  exact (h.resolve_left fun k => uc_away g na (k.1 a sa) ea).2

theorem uc_square (g : uc_base Q e o G) (ra : Radial Q e a) :
    a=o ∨ ∃ H J t, sc_pair Q H J ∧ H e t ∧ H t a := by
  obtain ⟨_,_,_,_,_,test⟩ := g.2.2.2.2
  rcases test _ ra with eq|⟨M,N,_,k,m,w,sa,ak,_⟩
  · exact .inl eq
  obtain ⟨_,r,ea⟩ := co_trace m w
  obtain ⟨H,J,p,_,sq⟩ := uc_factor g r sa
    (fun z => z k ak) ⟨a,ra,fun _ => Iff.rfl⟩ m
  obtain ⟨t,et,ta⟩ := (sq _ _).mp ea
  exact .inr ⟨H,J,t,p,et,ta⟩

theorem uc_roots (g : uc_base Q e o G) (d : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a b, SameRow R a b → a=b)
    (p : Spine R E I O) {a : Y} (ra : Radial R E a) :
    ∃ t, Times R E I t t a := by
  obtain ⟨x,dx,_,rx⟩ := d.flip.ray de ra
  rcases uc_square g rx with rfl|⟨H,J,t,m,et,tx⟩
  · obtain rfl := sep _ _ (d.same_row dx dz)
    exact ⟨_,p.times_zero_left (zero_axis p.origin)⟩
  obtain ⟨b,db⟩ := d.left t
  have u := ir_pair d m
  have eb : ir_push F H E b := ⟨_,_,de,db,et⟩
  exact ⟨b,sc_product p u eb ((p.aligned_axis _).mp (u.1.aligned eb)) ⟨_,_,db,dx,tx⟩⟩

/-- The transverse trials already yield a separated chart. No assertion
about commutativity of the scalar products is needed for this step. -/
theorem uc_plane (g : uc_base Q e o M) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E I O : Y),
      Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧ DistinctAxis Q e ∧
      G e E ∧ G o O ∧ Spine R E I O ∧ Anchor R E := by
  have sym := g.1
  have st := uc_stage g
  have zero := st.2.1
  have ne := ex_live_e sym g.2.1
  have loc := uc_initial g
  have ax := co_axes st
  have s := sx_graph sym zero ne
  have ret := loc.1
  have turns := g.2.2.2
  have turn := turns.1
  have move := uc_step g
  have step := gr_turn_step sym zero move turn ax ret
  have test := tr_resolve sym zero move
  obtain ⟨f,U,ef,br,fe,trial⟩ := turns.2
  have nf : ¬ Origin Q f := fun h => ne ((br.origin fe).mp h)
  have r := mt_probes st br trial
  have reach := sc_reach sym zero ne step ret s ax (gr_orient s turn) test nf ef
  obtain ⟨M,a,m,ao,oe,ae,keep⟩ := step
  have sl : Slide Q f M := ⟨m,fun {x y} => keep f ef nf x y⟩
  obtain ⟨Y,R,G,d,sep⟩ := gr_rows sym zero ne ax turn nf sl ao oe ae reach
  obtain ⟨E,de⟩ := d.left e
  obtain ⟨F,df⟩ := d.left f
  obtain ⟨O,dz⟩ := d.left o
  obtain ⟨A,da⟩ := d.left a
  have sy := ir_push_sym d sym
  have zo := (d.origin dz).mp zero
  have live : ¬ Origin R E := fun silent => ne ((d.origin de).mpr silent)
  have eq := sx_graph sy zo live
  have axis := rs_orbit sy zo live (rs_orbit_map d de dz sep loc)
  have rot : Orient (sx_edges R E O) E := by
    apply gr_orient eq
    intro b
    obtain ⟨x,xb⟩ := d.right b
    obtain ⟨y,T,m,xy,h⟩ := turn x
    obtain ⟨c,yc⟩ := d.left y
    have br : Bridge R R (ir_push G T) := by
      refine ⟨ir_total d m.left,ir_onto d m.right,?_⟩
      rintro _ _ _ _ ⟨a,u,xa,uc,r⟩ ⟨b,v,yb,vd,s⟩
      exact (d.edge xa yb).symm.trans ((m.edge r s).trans (d.edge uc vd))
    exact ⟨c,_,br,⟨x,y,xb,yc,xy⟩,(ir_aligned d de yc).mp h⟩
  have thin : Thin R := fun row no => no (sep _ _ row)
  have x0 : ir_push G M A O := ⟨_,_,da,dz,ao⟩
  have x1 : ir_push G M O E := ⟨_,_,dz,de,oe⟩
  obtain ⟨I,p,anc⟩ := gr_spine sy zo thin eq axis rot
    (rb_slide_map d df sl) x1 x0 ((d.edge da de).mp ae) (rb_reach_map d de df reach)
    ⟨E,_,ir_turn d sym r,⟨_,_,df,de,fe⟩,⟨E,.inl rfl,fun _ => Iff.rfl⟩⟩
  exact ⟨Y,R,G,E,I,O,d,sep,co_distinct st,de,dz,p,anc⟩

end

/-! ## ReturnUnitColumn -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b c d h i j k l m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {H J : X → X → Prop}

/-- Moving the columns preserves the simultaneous action of the
column motion itself. -/
theorem uc_column (sym : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D) :
    sc_pair (ProbeHit Q D) D D :=
  lm_twist_pair sym d

/-- On the moved incidence two applications restore the original row. -/
theorem uc_twice (sym : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (sy : ∀ x y, ProbeHit Q D x y → ProbeHit Q D y x)
    (xy : D x y) (yz : D y z) : SameRow (ProbeHit Q D) x z :=
  (lm_twist_row sym d).mpr (fun t => (lm_iv sym d sy xy yz t).symm)

/-- A common positive column can be pulled back or pushed forward.
Different choices of its image agree because the first leg is onto. -/
theorem uc_common (d : sc_pair Q D D) :
    co_overlap Q H J ↔ co_overlap (ProbeHit Q D) H J := by
  constructor
  · rintro ⟨x,y,z,k,p,q,yk,zk⟩
    obtain ⟨a,ak⟩ := d.1.2.1 k
    exact ⟨x,y,z,a,p,q,⟨k,ak,yk⟩,⟨k,ak,zk⟩⟩
  rintro ⟨x,y,z,k,p,q,⟨a,ka,ya⟩,⟨b,kb,zb⟩⟩
  obtain ⟨u,uz⟩ := d.1.2.1 z
  exact ⟨x,y,z,a,p,q,ya,(d.2.2 uz ka).mp ((d.2.2 uz kb).mpr zb)⟩

theorem uc_column_line (sym : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D) :
    LineMotion Q H ↔ LineMotion (ProbeHit Q D) H := by
  have al (k x) : Aligned (ProbeHit Q D) k x ↔ Aligned Q k x :=
    exists_congr fun _ => and_congr (lm_twist_ray sym d) (lm_twist_row sym d)
  refine ⟨fun h => ⟨h.1,h.2.1,?_⟩,fun h => ⟨h.1,h.2.1,?_⟩⟩
  · intro x y xy k
    exact (al k _).trans ((h.2.2 xy k).trans (al k _).symm)
  intro x y xy k
  exact (al k _).symm.trans ((h.2.2 xy k).trans (al k _))

/-- The first leg survives any change of columns. Conjugate the
second leg by the column motion, with the reverse relation on exit. -/
theorem uc_conjugate (sym : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (h : sc_pair Q H H) : ∃ J, sc_pair (ProbeHit Q D) H J := by
  have m := sc_join (sc_join d h) (rb_shift_back d)
  refine ⟨_,(uc_column_line sym d).mp h.1,(uc_column_line sym d).mp m.1,?_⟩
  rintro x y u v xu ⟨j,⟨i,yi,ij⟩,vj⟩
  exact (rb_hit sym d yi x).trans ((h.2.2 xu ij).trans (rb_hit sym d vj u).symm)

/-- Once the two orders of the motions agree on rows, simultaneous
preservation is equivalent on both presentations. -/
theorem uc_column_iff (sym : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (c : rs_natural (ProbeHit Q D) D H) :
    sc_pair Q H H ↔ sc_pair (ProbeHit Q D) H H := by
  have col {a b : X} (row : SameRow (ProbeHit Q D) a b) (u : X) : Q u a ↔ Q u b := by
    have r := (lm_twist_row sym d).mp row
    exact ⟨fun h => sym _ _ ((r u).mp (sym _ _ h)),fun h => sym _ _ ((r u).mpr (sym _ _ h))⟩
  constructor
  · intro h
    have l := (uc_column_line sym d).mp h.1
    refine ⟨l,l,?_⟩
    intro x y u v xu yv
    obtain ⟨i,yi⟩ := d.1.1 y
    obtain ⟨j,vj⟩ := d.1.1 v
    obtain ⟨k,ik⟩ := h.1.1 i
    exact (rb_hit sym d yi x).trans ((h.2.2 xu ik).trans
      ((col (c yi yv vj ik) u).symm.trans (rb_hit sym d vj u).symm))
  intro h
  have l := (uc_column_line sym d).mpr h.1
  refine ⟨l,l,?_⟩
  intro x y u v xu yv
  obtain ⟨i,iy⟩ := d.1.2.1 y
  obtain ⟨j,ij⟩ := h.1.1 i
  obtain ⟨k,jk⟩ := d.1.1 j
  exact (rb_hit sym d iy x).symm.trans ((h.2.2 xu ij).trans
    ((rb_hit sym d jk u).trans (col (c iy ij jk yv) u)))

end

/-! ## ReturnFrameTransfer -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a d h k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A B H J P T : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- A walk can be replayed in a second incidence with the same
empty rows and quiet directions. Match its layers pointwise so no
equality of predicates is necessary. -/
theorem cf_walk_transfer {R : X → X → Prop}
    (quiet : ∀ x y, sx_quiet R x y ↔ sx_quiet Q x y)
    (org : ∀ x, Origin R x ↔ Origin Q x) (w : ge_walk Q e M S a) :
    ∃ B, ge_walk R e M B a ∧ ∀ x, B x ↔ S x := by
  apply w (fun A x => ∃ B, ge_walk R e M B x ∧ ∀ z, B z ↔ A z)
  · intro x ex
    exact ⟨sx_quiet R e,fun _ init _ => init x ex,quiet e⟩
  rintro A x y ⟨B,r,eq⟩ xy
  refine ⟨sx_next R B,fun P init step => step B x y (r P init step) xy,?_⟩
  intro z
  exact exists_congr fun t => and_congr (not_congr (org t))
    (and_congr (eq t) (quiet t z))

/-- The unique empty row is fixed by every incidence bridge.
Thus the same bridge preserves the opposite presentation. -/
theorem cf_flip_bridge (zero : ∀ x, Origin Q x ↔ x=o) (d : Bridge Q Q D) :
    Bridge (po_flip Q o) (po_flip Q o) D := by
  obtain ⟨x,ox⟩ := d.left o
  have eq := (zero x).mp ((d.origin ox).mp ((zero o).mpr rfl))
  exact po_carry d (eq ▸ ox)

/-- Pull the isolating column back along the opposite motion. Every
possible image of the new column yields the same comparison, even
when the names of the image need not agree. -/
theorem cf_flip_trials (p : po_map Q o)
    (ray : ∀ x y, Radial (po_flip Q o) x y ↔ Radial Q x y)
    (quiet : ∀ x y, sx_quiet (po_flip Q o) x y ↔ sx_quiet Q x y)
    (org : ∀ x, Origin (po_flip Q o) x ↔ Origin Q x)
    (pair : ∀ H J, sc_pair (po_flip Q o) H J ↔ sc_pair Q H J)
    (trial : co_trials Q e o D) : co_trials (po_flip Q o) e o D := by
  intro a ra
  rcases trial _ ((ray _ _).mp ra) with eq|⟨H,J,S,k,h,w,sa,ak,pin,test⟩
  · exact .inl eq
  obtain ⟨B,v,eq⟩ := cf_walk_transfer quiet org w
  obtain ⟨l,lk⟩ := p.1.1.2.1 k
  refine .inr ⟨H,J,B,l,(pair _ _).mpr h,v,(eq a).mpr sa,⟨k,lk,ak⟩,?_,
    (uc_common p.1).mp test⟩
  rintro z bz ⟨t,lt,zt⟩
  obtain ⟨u,uz⟩ := p.1.1.2.1 z
  exact pin z ((eq z).mp bz) ((p.1.2.2 uz lk).mp ((p.1.2.2 uz lt).mpr zt))

/-- Both the general alignments and the selected transverse return
use the very same bridges after the column reversal. -/
theorem cf_flip_turns (zero : ∀ x, Origin Q x ↔ x=o) (p : po_map Q o)
    (ray : ∀ x y, Radial (po_flip Q o) x y ↔ Radial Q x y)
    (al : ∀ x y, Aligned (po_flip Q o) x y ↔ Aligned Q x y)
    (quiet : ∀ x y, sx_quiet (po_flip Q o) x y ↔ sx_quiet Q x y)
    (org : ∀ x, Origin (po_flip Q o) x ↔ Origin Q x)
    (pair : ∀ H J, sc_pair (po_flip Q o) H J ↔ sc_pair Q H J)
    (turns : co_turns Q e o) : co_turns (po_flip Q o) e o := by
  obtain ⟨turn,f,D,q,d,fe,trial⟩ := turns
  refine ⟨?_,f,D,(quiet _ _).mpr q,cf_flip_bridge zero d,fe,
    cf_flip_trials p ray quiet org pair trial⟩
  intro x
  obtain ⟨y,T,m,xy,ey⟩ := turn x
  exact ⟨y,T,cf_flip_bridge zero m,xy,(al _ _).mpr ey⟩

end

/-! ## ReturnFrameFlip -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o a b d h j k x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}
variable {U V : X → X → Prop}

/-- A paired motion respects negation by linearity. This does not
assume that arbitrary paired actions commute with each other. -/
theorem cf_compare (g : cf_seed Q e o M) (d : sc_pair Q U V)
    (xu : U x u) (yv : V y v) :
    po_flip Q o x y ↔ po_flip Q o u v := by
  have p := cf_opposite g
  obtain ⟨a,ya⟩ := p.1.1.1 y
  obtain ⟨b,ab⟩ := d.2.1.1 a
  have neg : po_neg Q o v b :=
    cf_linear g (sc_swap g.1 d) yv ab (cf_pair g (sc_swap g.1 d)).2 ya
  exact (cf_read g p ya).trans ((d.2.2 xu ab).trans (cf_read g p neg).symm)

/-- Conjugating the column motion and then reading the inverse
    column change recovers exactly the same pair, even on repeated names. -/
theorem cf_pairs (g : cf_seed Q e o M) (p : po_map Q o) :
    sc_pair (po_flip Q o) U V ↔ sc_pair Q U V := by
  constructor
  · intro h
    have t := mi_conjugate g.1 p.1 h
    refine ⟨t.1,(mi_line g.1 p.1).mp h.2.1,?_⟩
    intro x y u v xu yv
    obtain ⟨a,ya⟩ := p.1.1.1 y
    obtain ⟨b,vb⟩ := p.1.1.1 v
    have q := cf_compare g t xu
      (show Chain (Chain (Reverse (po_neg Q o)) V) (po_neg Q o) a b from
        ⟨v,⟨y,ya,yv⟩,vb⟩)
    exact (cf_read g p (p.2 ya)).symm.trans (q.trans (cf_read g p (p.2 vb)))
  intro h
  exact ⟨(mi_line g.1 p.1).mpr h.1,(mi_line g.1 p.1).mpr h.2.1,
    fun a b => cf_compare g h a b⟩

/-- The changed step is the old displacement after reversal of the
    input. In particular the image of zero is unchanged. -/
theorem cf_step (g : cf_seed Q e o M) :
    ex_shift (po_flip Q o) e o (Chain (po_neg Q o) M) := by
  have p := cf_opposite g
  obtain ⟨j,oo⟩ := cf_neg_parallel g
  have t := chain_parallel j g.2.1.1
  refine ⟨⟨t.total,t.onto,?_⟩,⟨_,oo,g.2.1.2.1⟩,?_⟩
  · intro k _ _ _ _ nk xu yv
    exact (cf_same g p).trans ((t.compare (fun z => nk ((cf_org g p).mpr z)) xu yv).trans
      (cf_same g p).symm)
  rintro x y ⟨u,xu,uy⟩
  rcases g.2.1.2.2 u y uy with ue|⟨v,rv,yv⟩
  · obtain ⟨a,ea⟩ := p.1.1.1 e
    exact .inl ⟨a,ea,(p.1.2.2 (p.2 xu) ea).mp ue⟩
  obtain ⟨a,va,ra⟩ := cf_radial g p rv
  exact .inr ⟨a,(cf_ray g p).mpr ra,v,p.2 va,yv⟩

/-- Each recovered transverse trial works under the opposite incidence. -/
theorem cf_turn_change (g : cf_seed Q e o M) (turns : co_turns Q e o) :
    co_turns (po_flip Q o) e o := by
  have p := cf_opposite g
  exact cf_flip_turns (cf_empty g).2 p (fun _ _ => cf_ray g p)
    (fun _ _ => cf_ali g p) (fun _ _ => cf_quiet g p) (fun _ => cf_org g p)
    (fun _ _ => cf_pairs g p) turns

/-- A loop at the mark forces the corrected step to be translation
by the mark. The correction is the recovered additive inverse. -/
theorem cf_loop_step (g : cf_seed Q e o M) (loop : Q e e)
    (move : Chain (po_neg Q o) M x y) (sum : IntrinsicSum Q e x z) :
    SameRow Q y z := by
  obtain ⟨u,xu,uy⟩ := move
  obtain ⟨p,oo⟩ := cf_neg_parallel g
  obtain ⟨r,oe,_⟩ := cf_translate g (ex_live_e g.1 g.2.1)
  obtain ⟨t,to'⟩ := g.2.1.1.onto o
  have te := (g.2.1.2.2 t o to').resolve_right (fun ⟨a,_,oa⟩ => (cf_empty g).1 a oa)
  obtain ⟨a,ea⟩ := p.total e
  exact cf_rigid_contact g g.2.1.1 (chain_parallel p r) g.2.1.2.1
    ⟨o,oo,oe⟩ to' (show Chain (po_neg Q o) (IntrinsicSum Q e) e o from ⟨a,ea,ea⟩)
    te loop uy ⟨x,cf_neg_symm g xu,sum⟩

theorem cf_loop_base (g : cf_seed Q e o M) (turns : co_turns Q e o)
    (loop : Q e e) : uc_base (po_flip Q o) e o (Chain (po_neg Q o) M) := by
  refine ⟨cf_sym g (cf_opposite g),cf_step g,?_,cf_turn_change g turns⟩
  intro x _ xx
  obtain ⟨p,_,free⟩ := cf_translate g (ex_live_e g.1 g.2.1)
  obtain ⟨z,s⟩ := p.total x
  exact free x z s (cf_loop_step g loop xx s)

end

/-! ## ReturnFramePeriod -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {C : X → X → Prop}

/-- On a self-incident reference the original displacement interchanges
the two marks. Its square consequently fixes every row. -/
theorem cf_reflect (g : cf_seed Q e o M) (loop : Q e e) :
    M e o ∧ ∀ x y z, M x y → M y z → SameRow Q x z := by
  obtain ⟨a,ea⟩ := (cf_neg_parallel g).1.total e
  obtain ⟨w,ew⟩ := g.2.1.1.total e
  have row := cf_loop_step g loop (x:=a) ⟨e,cf_neg_symm g ea,ew⟩ ea
  have wo := (cf_empty g).2 w |>.mp (fun t wt => (cf_empty g).1 t ((row t).mp wt))
  subst w
  have oe := g.2.1.2.1
  exact ⟨ew,fun _ y _ xy yz => cf_centred g (chain_parallel g.2.1.1 g.2.1.1)
    ⟨e,oe,ew⟩ (ex_live_e g.1 g.2.1) ⟨o,ew,oe⟩ (fun _ => Iff.rfl) ⟨y,xy,yz⟩⟩

/-- Translation by e does not affect the projection in the quiet
direction f. -/
theorem cf_project (g : cf_seed Q e o M) (nf : ¬ Origin Q f)
    (q : sx_quiet Q e f) (sum : IntrinsicSum Q e x y) : Same Q f x y := by
  have law := cf_addition g
  have quiet := cf_reverse g nf q
  have zero : Same Q f o e :=
    fun t rt => ⟨fun a => (law.origin t a).elim,fun a => (quiet t rt a).elim⟩
  exact law.reversible.compatible nf zero ident (law.reversible.zero law.origin x).1 sum

/-- Remove the translated origin from each output. A common probe at
f and its second image makes the square of this centred motion fix f.
It therefore fixes all rows. -/
theorem cf_twice (g : cf_seed Q e o M) (q : sx_quiet Q e f)
    (fu : M f u) (uv : M u v) (rt : Radial Q f t) (ft : Q f t) (vt : Q v t) :
    Q e e ∨ Q u t := by
  let C := fun x z => ∃ y, M x y ∧ IntrinsicSum Q e z y
  obtain ⟨p,oe,_⟩ := cf_translate g (ex_live_e g.1 g.2.1)
  have m := g.2.1.1
  have c : Generation.Parallel Q C := parallel_join m p
  have oo : C o o := ⟨e,g.2.1.2.1,oe⟩
  have nf : ¬ Origin Q f := fun h => h _ ft
  obtain ⟨a,au⟩ := p.onto u
  have fa : C f a := ⟨u,fu,au⟩
  obtain ⟨b,ab⟩ := c.total a
  obtain ⟨w,aw,bw⟩ := id ab
  have same := (m.compare nf aw uv).mp (cf_project g nf q au)
  have bt := (cf_project g nf q bw t rt).mpr ((same t rt).mpr vt)
  have sq := chain_parallel c c
  have zero : Chain C C o o := ⟨o,oo,oo⟩
  have fb : Chain C C f b := ⟨a,fa,w,aw,bw⟩
  have fix := ge_touch (cf_aligned g sq zero fb) ft bt
  obtain ⟨_,d⟩ := cf_rigid_pair g c oo
  rcases cf_sign g d (fun _ y _ xy yz =>
      cf_centred g sq zero nf fb fix ⟨y,xy,yz⟩) with pos|neg
  · exact .inr ((cf_project g nf q au t rt).mp ((pos fa t).mp ft))
  obtain ⟨i,ei⟩ := m.total e
  obtain ⟨j,ji⟩ := p.onto i
  have inv : IntrinsicSum Q e j o := neg ⟨i,ei,ji⟩
  have row := (cf_addition g).single ji inv
  exact .inl ((g.2.1.2.2 _ _ ei).resolve_right
    (fun ⟨k,_,ik⟩ => (cf_empty g).1 _ ((row _).mp ik)))

/-- One and the same positive test covers both orientations. -/
theorem cf_period (g : cf_seed Q e o M) (turns : co_turns Q e o)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e) :
    (∃ u v t, M f u ∧ M u v ∧ Radial Q f t ∧ Q f t ∧ Q v t) ↔
    (Q e e ∨ ∀ x, Radial Q e x → ¬ M x x) := by
  have live := ex_live_e g.1 g.2.1
  have zero := (cf_empty g).1
  have ne : e≠o := fun eq => live (eq.symm ▸ zero)
  have localTest := cf_local g.1 g.2.1 turns ne q d fe
  constructor
  · rintro ⟨u,v,t,fu,uv,rt,ft,vt⟩
    exact (cf_twice g q fu uv rt ft vt).imp id (fun ut => localTest.mpr ⟨u,t,fu,rt,ft,ut⟩)
  have nf : ¬ Origin Q f := fun h => live ((d.origin fe).mp h)
  obtain ⟨a,ra,ea⟩ := (ex_decide g.1 g.2.1 g.2.2.1.1 e).resolve_right
    (fun s => zero e (((ex_contact_of g.1 g.2.1 q).2 _ _ g.2.1.2.1).mpr s))
  obtain ⟨t,ta,_,rt⟩ := d.flip.ray fe ra
  have ft := (d.edge fe ta).mpr ea
  obtain ⟨u,fu⟩ := g.2.1.1.total f
  obtain ⟨v,uv⟩ := g.2.1.1.total u
  intro h
  refine ⟨u,v,t,fu,uv,rt,ft,?_⟩
  rcases h with loop|free
  · exact ((cf_reflect g loop).2 f u v fu uv t).mp ft
  have base : uc_base Q e o M := ⟨g.1,g.2.1,free,turns⟩
  have sl := gr_turn_slides g.1 zero (uc_step base) turns.1
    (co_axes (uc_stage base)) g.2.2.1.1 nf q
  exact (sl.along uv t rt).mp ((sl.along fu t rt).mp ft)

end

/-! ## ReturnFrameDatum -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h l x y u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {H J P T : X → X → Prop}

/-- The input tests the old and new labels only on steps whose old
label meets the reference. The transverse bridge has one calibration
test. There is no column motion or distinguished polarity in this test. -/
def cf_frame (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
  (∀ x y, M x y → Q x e →
    (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
    (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b)) ∧
  ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D ∧
    ∃ u v t, M f u ∧ M u v ∧ Radial Q f t ∧ Q f t ∧ Q v t

def cf_datum (Q : X → X → Prop) :=
  (∀ H J, sc_pair Q H H → sc_pair Q J J → co_overlap Q H J) ∧
  ∃ e o M, cf_frame Q e o M

/-- Both marks have intrinsic roles before using the product test. -/
theorem cf_unmarked (h : cf_frame Q e o M) :
    e≠o ∧ Origin Q o ∧ co_turns Q e o ∧ cf_seed Q e o M := by
  obtain ⟨sym,s,l,f,d,q,b,fe,t,_⟩ := h
  have trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D :=
    ⟨f,d,q,b,fe,t⟩
  have ne := cf_marks sym s l trial
  have free := cf_free sym s ne trial
  have turn := cf_turns sym s free l trial
  have zero := cf_origin sym s free l trial
  exact ⟨ne,zero,turn,cf_seed_of sym s zero turn⟩

/-- On the original incidence exactly one of two observations suffices
to calibrate the displacement. The proof of exclusion follows below. -/
theorem cf_cases (h : cf_frame Q e o M) :
    uc_base Q e o M ∨ (Q e e ∧ uc_base (po_flip Q o) e o (Chain (po_neg Q o) M)) := by
  obtain ⟨_,_,turn,g⟩ := cf_unmarked h
  obtain ⟨sym,s,_,_,_,q,b,fe,_,c⟩ := h
  rcases (cf_period g turn q b fe).mp c with loop|free
  · exact .inr ⟨loop,cf_loop_base g turn loop⟩
  exact .inl ⟨sym,s,free,turn⟩

theorem cf_frame_of (sym : ∀ x y, Q x y → Q y x) (s : ex_shift Q e o M)
    (turns : co_turns Q e o) (ne : e≠o)
    (test : Q e e ∨ ∀ x, Radial Q e x → ¬ M x x) : cf_frame Q e o M := by
  obtain ⟨f,D,q,b,fe,t⟩ := turns.2
  have free := cf_moved sym s turns ne
  have g := cf_seed_of sym s (mt_origin sym s free turns) turns
  exact ⟨sym,s,cf_align sym s free turns,f,D,q,b,fe,t,
    (cf_period g turns q b fe).mpr test⟩

theorem cf_plain (h : uc_base Q e o M) : cf_frame Q e o M :=
  cf_frame_of h.1 h.2.1 h.2.2.2 (mt_ne h.2.1 (h.2.2.1 e (.inl rfl))) (.inr h.2.2.1)

theorem cf_other (h : uc_base Q e o M) (r : Equivalent (po_flip Q o) P)
    (sym : ∀ x y, P x y → P y x) :
    cf_frame P e o (Chain (po_neg Q o) M) := by
  have g := cf_of_base h
  exact cf_frame_of sym (cf_move_step r (cf_step g))
    (cf_move_turns r (cf_turn_change g h.2.2.2)) (mt_ne h.2.1 (h.2.2.1 e (.inl rfl)))
    (.inl ((r _ _).mp (cf_calibrated h)))

/-- The reverse construction classifies a putative column motion by
addition on the adjusted relation. Neither the scalar field nor the
eventual solution is used. -/
theorem cf_recover (sym : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (h : uc_base (ProbeHit Q D) e o M) : ∃ N, cf_frame Q e o N := by
  have p := uc_column sym d
  have g := cf_of_base h
  rcases cf_sign g p (fun _ _ _ xy yz => uc_twice sym d h.1 xy yz) with fixed|neg
  · have r : Equivalent (ProbeHit Q D) Q := by
      intro x y
      obtain ⟨v,yv⟩ := d.1.1 y
      exact (Iff.intro (h.1 _ _) (h.1 _ _)).trans ((fixed yv x).trans
        ((Iff.intro (h.1 _ _) (h.1 _ _)).trans (lm_undo sym d h.1 yv x)))
    exact ⟨M,cf_plain (cf_move_base r h)⟩
  have r : Equivalent (po_flip (ProbeHit Q D) o) Q := by
    intro x y
    obtain ⟨v,yv⟩ := d.1.1 y
    exact (cf_read g (cf_opposite g) (neg yv)).trans (lm_undo sym d h.1 yv x)
  exact ⟨_,cf_other h r sym⟩

/-- Eliminate the column motion at fixed marks, before the test for
simultaneous products. The displacement can change with the face. -/
theorem cf_marked :
    (∃ M, cf_frame Q e o M) ↔
      (∀ x y, Q x y → Q y x) ∧ ∃ D M, sc_pair Q D D ∧ uc_base (ProbeHit Q D) e o M := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨h.1,?_⟩
    rcases cf_cases h with b|⟨_,b⟩
    · exact ⟨Eq,M,sc_refl Q,cf_move_base (fun x y => (identity_probe x y).symm) b⟩
    exact ⟨_,_,(cf_opposite (cf_unmarked h).2.2.2).1,b⟩
  rintro ⟨sym,_,_,d,h⟩
  exact cf_recover sym d h

end

/-! ## ReturnProbeOrbit -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h k x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {G : X → X → Prop}

/-- A comparison inside the simultaneous orbit forces that symmetry
to square to the identity on every row, even away from the reference. -/
theorem pc_involution (g : cf_seed Q e o M) (h : sc_pair Q G G)
    (ea : G e a) (hit : Q e a) :
    ∀ x y z, G x y → G y z → SameRow Q x z := by
  obtain ⟨p,oo⟩ := cf_pair g h
  obtain ⟨b,ab⟩ := p.total a
  have sq := chain_parallel p p
  have fix : Chain G G o o := ⟨o,oo,oo⟩
  have eb : Chain G G e b := ⟨a,ea,ab⟩
  have row := ge_touch (cf_aligned g sq fix eb) hit (g.1 _ _ ((h.2.2 ea ab).mp hit))
  exact fun _ y _ xy yz => cf_centred g sq fix (ex_live_e g.1 g.2.1) eb row ⟨y,xy,yz⟩

/-- A simultaneous orbit containing one positive comparison identifies
the two possible calibrations before any product test. -/
theorem pc_static (g : cf_seed Q e o M) :
    (∃ G a, sc_pair Q G G ∧ G e a ∧ Q e a) ↔ Q e e ∨ po_flip Q o e e := by
  constructor
  · rintro ⟨G,a,h,ea,hit⟩
    rcases cf_sign g h (pc_involution g h ea hit) with fixed|neg
    · exact .inl ((fixed ea e).mpr (g.1 _ _ hit))
    exact .inr ⟨a,neg ea,hit⟩
  rintro (loop|⟨a,neg,hit⟩)
  · exact ⟨Eq,e,sc_refl Q,rfl,loop⟩
  exact ⟨po_neg Q o,a,(cf_opposite g).1,neg,hit⟩

/-- Contact with the additive opposite characterizes translation. -/
theorem pc_translate (g : cf_seed Q e o M) :
    po_flip Q o e e ↔
      ∀ x y z, M x y → IntrinsicSum Q e x z → SameRow Q y z := by
  constructor
  · rintro ⟨a,ea,hit⟩ x y z xy xz
    obtain ⟨p,oe,_⟩ := cf_translate g (ex_live_e g.1 g.2.1)
    obtain ⟨t,to'⟩ := g.2.1.1.onto o
    have te := (g.2.1.2.2 t o to').resolve_right (fun ⟨k,_,ok⟩ => (cf_empty g).1 k ok)
    exact cf_rigid_contact g g.2.1.1 p g.2.1.2.1 oe to' ea te (g.1 _ _ hit) xy xz
  intro translation
  obtain ⟨a,ea⟩ := (cf_neg_parallel g).1.total e
  obtain ⟨z,az⟩ := g.2.1.1.total a
  have row := translation a z o az ea
  have ae := (g.2.1.2.2 _ _ az).resolve_right
    (fun ⟨t,_,zt⟩ => (cf_empty g).1 _ ((row _).mp zt))
  exact ⟨a,ea,g.1 _ _ ae⟩

/-- The orbit observation and the transverse two-step observation
are equivalent already on the additive geometry. -/
theorem pc_probe (g : cf_seed Q e o M) (q : sx_quiet Q e f)
    (d : Bridge Q Q D) (fe : D f e) :
    (∃ G a, sc_pair Q G G ∧ G e a ∧ Q e a) ↔
      ∃ u v t, M f u ∧ M u v ∧ Radial Q f t ∧ Q f t ∧ Q v t := by
  have live := ex_live_e g.1 g.2.1
  have zero := (cf_empty g).1
  have nf : ¬ Origin Q f := fun h => live ((d.origin fe).mp h)
  obtain ⟨p,oe,_⟩ := cf_translate g live
  apply (pc_static g).trans
  constructor
  · intro alt
    obtain ⟨a,ra,ea⟩ := (ex_decide g.1 g.2.1 g.2.2.1.1 e).resolve_right
      (fun s => zero e (((ex_contact_of g.1 g.2.1 q).2 _ _ g.2.1.2.1).mpr s))
    obtain ⟨t,ta,_,rt⟩ := d.flip.ray fe ra
    have ft := (d.edge fe ta).mpr ea
    obtain ⟨u,fu⟩ := g.2.1.1.total f
    obtain ⟨v,uv⟩ := g.2.1.1.total u
    refine ⟨u,v,t,fu,uv,rt,ft,?_⟩
    rcases alt with loop|flip
    · exact ((cf_reflect g loop).2 f u v fu uv t).mp ft
    have along {x y} (xy : M x y) (xt : Q x t) : Q y t := by
      obtain ⟨z,xz⟩ := p.total x
      exact ((pc_translate g |>.mp flip) x y z xy xz t).mpr ((cf_project g nf q xz t rt).mp xt)
    exact along uv (along fu ft)
  rintro ⟨u,v,t,fu,uv,rt,ft,vt⟩
  rcases cf_twice g q fu uv rt ft vt with loop|ut
  · exact .inl loop
  obtain ⟨a,au⟩ := p.onto u
  have at' := (cf_project g nf q au t rt).mpr ut
  exact .inr ((pc_translate g).mpr fun _ _ _ xy xz =>
    cf_rigid_contact g g.2.1.1 p g.2.1.2.1 oe fu au ft at' xy xz)

end

/-! ## ReturnOrbitContact -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a d h l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A G : X → X → Prop}

/-- A single contact inside a simultaneous orbit calibrates all the
radial matches. Only contacts of e need a turn. -/
def oc_frame (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
  (∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a) ∧
  ∃ G u f D, sc_pair Q G G ∧ G e u ∧ Q e u ∧
    sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ oc_matches Q e o u D

/-- Neither mark distinctness nor alignment of displaced labels has
to be included in the contact test. The same displacement works. -/
theorem oc_source (p : oc_frame Q e o M) :
    e≠o ∧ Origin Q o ∧ co_turns Q e o ∧ cf_seed Q e o M := by
  obtain ⟨s,m,l,G,u,f,D,h,gu,eu,q,d,fe,r⟩ := p
  obtain ⟨ne,z,t⟩ := aw_direct s m l ⟨G,u,h,gu,eu,fun ne => (oc_pin s ne eu r).2⟩
    ⟨f,D,q,d,fe,oc_trials eu r⟩
  exact ⟨ne,z,t,cf_seed_of s m z t⟩

theorem oc_forward (p : oc_frame Q e o M) : cf_frame Q e o M := by
  obtain ⟨ne,z,t,g⟩ := oc_source p
  obtain ⟨s,m,_,G,u,f,D,h,gu,eu,q,d,fe,r⟩ := p
  have probe := (pc_probe g q d fe).mp ⟨G,u,h,gu,eu⟩
  refine ⟨s,m,?_,f,D,q,d,fe,(oc_trials eu r).1,probe⟩
  intro x y _ xe
  obtain ⟨a,A,v,xa,ea⟩ := t.1 x
  obtain ⟨w,ew⟩ := v.left e
  exact ⟨⟨a,A,v,xa,ea,fun eq => z w (eq ▸ (v.edge xa ew).mp xe)⟩,t.1 y⟩

/-- The previous frame supplies the simpler observations for every
contact used for calibration, at the very same e, o and M. -/
theorem oc_backward (p : cf_frame Q e o M) : oc_frame Q e o M := by
  obtain ⟨_,z,t,g⟩ := cf_unmarked p
  obtain ⟨s,m,_,f,D,q,d,fe,trial,obs⟩ := p
  obtain ⟨G,u,h,gu,eu⟩ := (pc_probe g q d fe).mpr obs
  have st : co_stage Q e o := ⟨s,z,⟨M,m⟩,t.1,co_axis trial⟩
  exact ⟨s,m,fun x _ => t.1 x,G,u,f,D,h,gu,eu,q,d,fe,
    oc_of_trials st d trial q fe eu⟩

theorem oc_marked : oc_frame Q e o M ↔ cf_frame Q e o M :=
  ⟨oc_forward,oc_backward⟩

end

/-! ## ReturnReadingCentre -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c h i j k l x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {M : X → X → Prop}
variable {G H P T : X → X → Prop}

/-- A motion with a fixed label and a recurring positive comparison
absent at that label cannot move the origin. Translate the fixed label
to the origin and transfer the recurring reading along its direction. -/
theorem rg_centre (g : cf_seed Q e o M) (p : Generation.Parallel Q P)
    (xx : P x x) (yz : P y z) (yk : Q y k) (zk : Q z k) (miss : ¬ Q x k)
    (ob : P o b) : b=o := by
  obtain ⟨T,r,ox⟩ := cf_move g x
  let H := fun i j => ∃ l, Chain T P i l ∧ T j l
  have h : Generation.Parallel Q H := parallel_join (chain_parallel r p) r
  have oo : H o o := ⟨x,⟨x,ox,xx⟩,ox⟩
  obtain ⟨a,ay⟩ := r.onto y
  obtain ⟨c,cz⟩ := r.onto z
  have ac : H a c := ⟨z,⟨y,ay,yz⟩,cz⟩
  have nk : ¬ Origin Q k := fun n => n y (g.1 _ _ yk)
  have eq := (r.compare nk ay cz).mpr (rb_shift_meet g.1 yk zk)
  apply (cf_classify g b).1.mp
  intro i bi
  have hit : ¬¬ ∃ t, Radial Q k t ∧ Q a t := by
    intro no
    have silent : Same Q k a o :=
      fun t rt => ⟨fun at' => (no ⟨t,rt,at'⟩).elim,fun ot => ((cf_empty g).1 t ot).elim⟩
    exact miss (((r.compare nk ay ox).mp silent k (.inl rfl)).mp yk)
  apply hit
  rintro ⟨t,rt,at'⟩
  have row := ge_touch (cf_aligned g h oo ac) at' ((eq t rt).mp at')
  obtain ⟨u,uo⟩ := r.onto o
  obtain ⟨v,vb⟩ := r.onto b
  have uv : H u v := ⟨b,⟨o,uo,ob⟩,vb⟩
  have same := cf_centred g h oo (fun n => n t at') ac row uv
  exact (cf_empty g).1 i ((dc_parallel_row g.1 r uo vb same i).mpr bi)

/-- At a stationary label ask for just one positive comparison elsewhere
that the label lacks and that returns after two steps. -/
def rg_recur (Q M : X → X → Prop) :=
  ∀ x, M x x → ∃ y z w k, M y z ∧ M z w ∧ Q y k ∧ Q w k ∧ ¬ Q x k

theorem rg_stop (g : cf_seed Q e o M) (r : rg_recur Q M) (xx : M x x) :
    M e o ∧ Q e e := by
  obtain ⟨y,z,w,k,yz,zw,yk,wk,miss⟩ := r x xx
  obtain ⟨b,eb⟩ := g.2.1.1.total e
  have bo := rg_centre g (chain_parallel g.2.1.1 g.2.1.1)
    (x:=x) ⟨x,xx,xx⟩ (y:=y) (z:=w) ⟨z,yz,zw⟩ yk wk miss (b:=b) ⟨e,g.2.1.2.1,eb⟩
  subst b
  exact ⟨eb,(g.2.1.2.2 _ _ eb).resolve_right (fun ⟨k,_,ok⟩ => (cf_empty g).1 _ ok)⟩

/-- A single recurring comparison in the stationary case yields
the old orbit calibration, with no simultaneous motion supplied. -/
theorem rg_orbit (g : cf_seed Q e o M) (turns : co_turns Q e o) (r : rg_recur Q M) :
    ∃ G a, sc_pair Q G G ∧ G e a ∧ Q e a := by
  apply (pc_static g).mpr
  obtain ⟨b,eb⟩ := g.2.1.1.total e
  rcases (cf_classify g b).2 with eq|⟨k,bk⟩
  · subst b
    exact .inl ((g.2.1.2.2 _ _ eb).resolve_right (fun ⟨t,_,ot⟩ => (cf_empty g).1 _ ot))
  have no (x : X) (_ : Radial Q e x) (xx : M x x) : False := by
    have row := dc_parallel_row g.1 g.2.1.1 eb (rg_stop g r xx).1 (fun _ => Iff.rfl)
    exact (cf_empty g).1 k ((row k).mp bk)
  exact .inr (cf_calibrated ⟨g.1,g.2.1,no,turns⟩)

theorem rg_from_orbit (g : cf_seed Q e o M)
    (orbit : ∃ G a, sc_pair Q G G ∧ G e a ∧ Q e a) : rg_recur Q M := by
  intro x xx
  rcases (pc_static g).mp orbit with ee|opp
  · have eo := (cf_reflect g ee).1
    refine ⟨e,o,e,e,eo,g.2.1.2.1,ee,ee,?_⟩
    intro xe
    have quiet : sx_quiet Q e o := fun t _ => (cf_empty g).1 t
    exact ((ex_contact_of g.1 g.2.1 quiet).2 x x xx).mp xe e (.inl rfl) xe
  obtain ⟨p,_,free⟩ := cf_translate g (ex_live_e g.1 g.2.1)
  obtain ⟨y,xy⟩ := p.total x
  exact (free _ _ xy ((pc_translate g).mp opp x x y xx xy)).elim

end

/-! ## ReturnReadingFrame -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a d h x y z u t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {G : X → X → Prop}

/-- Incidence, displacement and two directions of observation.
Every positive reading is visible in the sense that no occupied
row is silent on both directions. -/
def rdr_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
  (∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a) ∧
  ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧
    (∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x) ∧ rg_keep Q e o D

/-- Before testing recurrence the frame already supplies the origin,
all the turns and the intermediate additive geometry. -/
theorem rdr_geometry (h : rdr_base Q e o M) :
    Origin Q o ∧ co_turns Q e o ∧ cf_seed Q e o M := by
  obtain ⟨sym,step,loc,f,D,q,d,fe,seen,r⟩ := h
  obtain ⟨axis,angles⟩ := rg_keep_axis r
  have zero := rg_empty sym step loc q d fe axis seen
  have turn := rg_turns sym step loc zero axis d fe seen
  have st : co_stage Q e o := ⟨sym,zero,⟨M,step⟩,turn,axis⟩
  have nf : ¬ Origin Q f := fun z => ex_live_e sym step ((d.origin fe).mp z)
  obtain ⟨_,pin⟩ := rg_pin st q nf seen
  have turns : co_turns Q e o := ⟨turn,f,D,q,d,fe,rg_trials st q d fe pin angles⟩
  exact ⟨zero,turns,cf_seed_of sym step zero turns⟩

theorem rdr_restore (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (zero : Origin Q o) (turns : co_turns Q e o) : rdr_base Q e o M := by
  have g := cf_seed_of sym step zero turns
  obtain ⟨turn,f,D,q,d,fe,t⟩ := turns
  have nf : ¬ Origin Q f := fun z => ex_live_e sym step ((d.origin fe).mp z)
  have st : co_stage Q e o := ⟨sym,zero,⟨M,step⟩,turn,co_axis t⟩
  exact ⟨sym,step,fun x _ => turn x,f,D,q,d,fe,
    rg_seen_again g st t nf q,rg_saved g st t q d fe⟩

/-- A conditional return at a frozen point is exactly the previous
calibration. This comparison does not require a product recurrence. -/
theorem rdr_calibration (h : rdr_base Q e o M) :
    rg_recur Q M ↔ ∃ G a, sc_pair Q G G ∧ G e a ∧ Q e a := by
  obtain ⟨_,t,g⟩ := rdr_geometry h
  exact ⟨rg_orbit g t,rg_from_orbit g⟩

theorem rdr_marked :
    rdr_base Q e o M ∧ rg_recur Q M ↔ oc_frame Q e o M := by
  constructor
  · rintro ⟨h,r⟩
    obtain ⟨G,u,p,gu,eu⟩ := (rdr_calibration h).mp r
    obtain ⟨z,t,_⟩ := rdr_geometry h
    obtain ⟨turn,f,D,q,d,fe,trial⟩ := t
    have st : co_stage Q e o := ⟨h.1,z,⟨M,h.2.1⟩,turn,co_axis trial⟩
    exact ⟨h.1,h.2.1,h.2.2.1,G,u,f,D,p,gu,eu,q,d,fe,oc_of_trials st d trial q fe eu⟩
  intro h
  obtain ⟨_,zero,t,g⟩ := oc_source h
  obtain ⟨G,u,_,_,p,gu,eu,_⟩ := h.2.2.2
  exact ⟨rdr_restore h.1 h.2.1 zero t,rg_from_orbit g ⟨G,u,p,gu,eu⟩⟩

end

/-! ## ReturnContactBase -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h k x y z w v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {V : X → X → Prop}

/-- Compare only contacts with e. For each transverse reading on this
contact set, one forward turn must align every row giving that reading.
Neither global visibility nor reflection of incidence is supplied. -/
def cpx_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
  ∃ f D, sx_quiet Q e f ∧ pmv_turn Q D f e ∧ pmv_keep Q e o D ∧
    ∀ x, Q x e → ∃ V : X → X → Prop, ∀ y, Q y e → Same Q f x y →
      ∃ b, pmv_turn Q V y b ∧ Aligned Q e b

theorem cpx_read (h : cpx_base Q e o M) : rdr_base Q e o M := by
  obtain ⟨sym,step,f,D,q,d,r,turn⟩ := h
  obtain ⟨upgrade,keep⟩ := cpx_reflect sym step q d r
  have v := upgrade D f e d
  have test : ∀ x, Q x e → ∃ V, Bridge Q Q V ∧
      ∀ y, Q y e → Same Q f x y → ∃ b, V y b ∧ Aligned Q e b := by
    intro x xe
    obtain ⟨V,t⟩ := turn x xe
    obtain ⟨a,p,_⟩ := t x xe (fun _ _ => Iff.rfl)
    refine ⟨V,upgrade V x a p,?_⟩
    intro y ye same
    obtain ⟨b,w,eb⟩ := t y ye same
    exact ⟨b,w.1,eb⟩
  obtain ⟨loc,proj⟩ := cpx_project (f := f) r test
  exact ⟨sym,step,loc,f,D,q,v,d.1,fun x => cpx_visible (x := x) sym step loc q v d.1 (rg_keep_axis keep).1 proj,keep⟩

/-- The same chart-free base can be recovered with the original
reference, origin candidate and displacement. -/
theorem cpx_restore (h : rdr_base Q e o M) : cpx_base Q e o M := by
  obtain ⟨zero,⟨turn,f,D,q,d,fe,t⟩,g⟩ := rdr_geometry h
  have nf : ¬ Origin Q f := fun z => ex_live_e h.1 h.2.1 ((d.origin fe).mp z)
  have st : co_stage Q e o := ⟨h.1,zero,⟨M,h.2.1⟩,turn,co_axis t⟩
  refine ⟨h.1,h.2.1,f,D,q,pmv_turn_of d fe,pmv_keep_of (rg_saved g st t q d fe),?_⟩
  intro x xe
  obtain ⟨V,v,k⟩ := cpx_turn (f := f) g st t nf q h.2.2.1 x xe
  refine ⟨V,?_⟩
  intro y ye agree
  obtain ⟨b,yb,eb⟩ := k y ye agree
  exact ⟨b,pmv_turn_of v yb,eb⟩

theorem cpx_base_iff : cpx_base Q e o M ↔ rdr_base Q e o M :=
  ⟨fun h => cpx_read h,fun h => cpx_restore h⟩

theorem cpx_marked :
    cpx_base Q e o M ∧ rg_recur Q M ↔ oc_frame Q e o M :=
  (and_congr (cpx_base_iff (Q := Q) (e := e) (o := o) (M := M)) (show rg_recur Q M ↔ rg_recur Q M from Iff.rfl)).trans rdr_marked

end

/-! ## ReturnParallelLabRead -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j k l x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A H J P V : X → X → Prop}

/-- Compare the contacts of e only when their images are silent
on f. Each individual contact must also admit a turn. -/
def pmx_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_step Q e o M ∧
  ∃ f D, sx_quiet Q e f ∧ pmv_turn Q D f e ∧ pmv_keep Q e o D ∧
    ∀ x u, M x u → Q x e → ∃ a V, pmv_turn Q V x a ∧ Aligned Q e a ∧
      (sx_quiet Q f u → ∀ y v, M y v → Q y e → sx_quiet Q f v →
        ∃ b, pmv_turn Q V y b ∧ Aligned Q e b)

theorem pmx_restore (h : cpx_base Q e o M) : pmx_base Q e o M := by
  obtain ⟨sym,step,f,D,q,d,r,turn⟩ := h
  have nf := pmv_live d (ex_live_e sym step)
  refine ⟨sym,⟨pmx_of step.1,step.2⟩,f,D,q,d,r,?_⟩
  intro x u xu xe
  obtain ⟨V,t⟩ := turn x xe
  obtain ⟨a,p,ea⟩ := t x xe (fun _ _ => Iff.rfl)
  refine ⟨a,V,p,ea,?_⟩
  intro fu y v yv ye fv
  exact t y ye ((step.1.compare nf xu yv).mpr
    (fun w rw => ⟨fun h => (fu w rw h).elim,fun h => (fv w rw h).elim⟩))

theorem pmx_project (r : pmv_keep Q e o D) (xe : Q x e) (ye : Q y e)
    (v : Bridge Q Q V) (xa : V x a) (ea : Aligned Q e a)
    (yb : V y b) (eb : Aligned Q e b) : SameRow Q x y := by
  obtain ⟨w,ew⟩ := v.left e
  have aw := (v.edge xa ew).mp xe
  have bw := (v.edge yb ew).mp ye
  apply (ir_push_row v xa yb).mpr
  rcases pmv_cover (pmv_axis r) ea with oa|⟨_,_,p,h⟩
  · rcases pmv_cover (pmv_axis r) eb with ob|⟨_,_,p,h⟩
    · exact fun t => (oa t).symm.trans (ob t)
    exact ge_touch ((p.1.2.2 h a).mp (total_aligned_flip ea)) aw bw
  exact ge_touch (total_aligned_flip ((p.1.2.2 h b).mp (total_aligned_flip eb))) aw bw

/-- The same witness that distinguishes the two readings rules
out a stationary axis before any reverse displacement is available. -/
theorem pmx_read (h : pmx_base Q e o M)
    (p : pmv_pair Q P J) (ei : P e i) (je : J j e) (it : Q i t) (jt : ¬ Q j t) :
    cpx_base Q e o M ∧ ∀ A, pmx_map Q A → Generation.Parallel Q A := by
  obtain ⟨sym,step,f,D,q,d,r,turn⟩ := h
  have out := ge_off sym (pmv_live d (pmx_live sym step)) q
  have upgrade : ∀ V a b, pmv_turn Q V a b → Bridge Q Q V :=
    fun _ _ _ => pmv_bridge sym (pmv_axis r) out
  have v := upgrade D f e d
  have keep : rg_keep Q e o D := by
    intro a ra
    rcases r _ ra with eq|⟨H,J',u,k⟩
    · exact .inl eq
    exact .inr ⟨H,J',pmv_reflect sym (pmv_axis r) out u,k⟩
  have move : ¬ rb_still Q e := by
    intro still
    have both := pmv_reflect sym (pmv_axis r) out p
    have irow := still _ _ both _ ei
    have jrow := still _ _ (rb_shift_back (sc_swap sym both)) _ je
    exact jt ((jrow t).mp ((irow t).mpr it))
  have loc : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
    intro x xe
    obtain ⟨u,xu⟩ := step.1.1 x
    obtain ⟨a,V,k,ea,_⟩ := turn x u xu xe
    exact ⟨a,V,upgrade V x a k,k.1,ea⟩
  have proj : ∀ x y u v, M x u → M y v → Q x e → Q y e →
      sx_quiet Q f u → sx_quiet Q f v → SameRow Q x y := by
    intro x y u w xu yw xe ye fu fw
    obtain ⟨a,V,k,ea,s⟩ := turn x u xu xe
    obtain ⟨b,l,eb⟩ := s fu y w yw ye fw
    exact pmx_project r xe ye (upgrade _ _ _ k) k.1 ea l.1 eb
  have joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x →
      sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
    intro x y ex fx ey fy
    obtain ⟨a,ax⟩ := step.1.2.1 x
    obtain ⟨b,by'⟩ := step.1.2.1 y
    have contact := (pmx_contact sym step q).2
    exact pmx_row sym step.1 ax by'
      (proj a b x y ax by' ((contact _ _ ax).mpr ex) ((contact _ _ by').mpr ey) fx fy)
  have stage := pmx_stage_of sym step loc q v d.1 (rg_keep_axis keep).1 move proj joint
  have all : ∀ A, pmx_map Q A → Generation.Parallel Q A :=
    fun _ => pmx_reflect stage step.1 step.2.1
  have zero := stage.2.1
  have seen (x : X) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x :=
    fun z xz => zero z ((joint x o ex fx (fun k _ => zero k) (fun k _ => zero k) z).mp xz)
  exact ⟨cpx_restore ⟨sym,⟨all M step.1,step.2⟩,loc,f,D,q,v,d.1,seen,keep⟩,all⟩

end

/-! ## ReturnEntryBase -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d i k m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J V : X → X → Prop}

/-- A target is determined by retaining the positive entries of a
reading on the reference row under its column action. -/
def ent_keep (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ ent_survives Q D H ∧
    ∀ z, (∀ u v, Chain H Q e u → J u v → Q z v) → z=a

theorem ent_axis (ek : Q e k) (r : ent_keep Q e o D) :
    ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  intro a ra
  rcases r _ ra with eq|⟨H,J,p,_,pin⟩
  · exact .inl eq
  obtain ⟨i,ei⟩ := p.1.1 e
  obtain ⟨z,iz⟩ := p.1.1 i
  obtain ⟨t,kt⟩ := p.2.1.1 k
  have target := pin z (by
    rintro u v ⟨b,eb,bu⟩ uv
    have ib := (p.1.2.2 eb i).mp (total_aligned_flip (p.1.aligned ei))
    have same := ge_touch ib (p.2.2 ei kt ek) (p.2.2 eb kt ek)
    exact p.2.2 iz uv ((same u).mpr bu))
  subst a
  exact .inr ⟨_,_,pmv_join p p,i,ei,iz⟩

theorem ent_local (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (q : sx_quiet Q e f) (d : pmv_turn Q D f e) :
    ent_keep Q e o D ↔ pmv_keep Q e o D := by
  have out := ge_off sym (pmv_live d (pmx_live sym step)) q
  constructor
  · intro r a ra
    obtain ⟨k,ke⟩ := (pmx_contact sym step q).1
    have axis := ent_axis (sym _ _ ke) r
    rcases r a ra with eq|⟨H,J,p,alive,pin⟩
    · exact .inl eq
    have m := pmv_reflect sym axis out p
    refine .inr ⟨H,J,p,(ent_overlap (pmv_bridge sym axis out d) m).mp alive,?_⟩
    intro z hits
    apply pin z
    rintro u v ⟨i,ei,iu⟩ uv
    obtain ⟨k,ku⟩ := p.2.1.2.1 u
    exact hits _ _ ((m.2.2 ei ku).mpr iu) ⟨u,ku,uv⟩
  intro r a ra
  rcases r a ra with eq|⟨H,J,p,prod,pin⟩
  · exact .inl eq
  have m := pmv_reflect sym (pmv_axis r) out p
  refine .inr ⟨H,J,p,(ent_overlap (pmv_bridge sym (pmv_axis r) out d) m).mpr prod,?_⟩
  intro z hits
  apply pin z
  rintro t v et ⟨u,tu,uv⟩
  obtain ⟨i,ei⟩ := p.1.1 e
  exact hits u v ⟨i,ei,p.2.2 ei tu et⟩ uv

def ent_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_step Q e o M ∧
  ∃ f D, sx_quiet Q e f ∧ pmv_turn Q D f e ∧ ent_keep Q e o D ∧
    ∀ x u, M x u → Q x e → ∃ a V, pmv_turn Q V x a ∧ Aligned Q e a ∧
      (sx_quiet Q f u → ∀ y v, M y v → Q y e → sx_quiet Q f v →
        ∃ b, pmv_turn Q V y b ∧ Aligned Q e b)

theorem ent_base_iff : ent_base Q e o M ↔ pmx_base Q e o M := by
  constructor
  · rintro ⟨sym,s,f,D,q,d,k,t⟩
    exact ⟨sym,s,f,D,q,d,(ent_local sym s q d).mp k,t⟩
  rintro ⟨sym,s,f,D,q,d,k,t⟩
  exact ⟨sym,s,f,D,q,d,(ent_local sym s q d).mpr k,t⟩

end

/-! ## ReturnMotionOmission -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i k l x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {B P T V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- Forward-only displacement and the single joint silence class
already exclude a reference direction with just one reading besides silence. -/
theorem pmr_partial (h : pmx_base Q e o M) :
    ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a := by
  obtain ⟨sym,step,f,D,q,d,r,turn⟩ := h
  have out := ge_off sym (pmv_live d (pmx_live sym step)) q
  have upgrade : ∀ V a b, pmv_turn Q V a b → Bridge Q Q V :=
    fun _ _ _ => pmv_bridge sym (pmv_axis r) out
  have v := upgrade D f e d
  have loc : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
    intro x xe
    obtain ⟨u,xu⟩ := step.1.1 x
    obtain ⟨a,V,k,ea,_⟩ := turn x u xu xe
    exact ⟨a,V,upgrade V x a k,k.1,ea⟩
  have proj : ∀ x y u v, M x u → M y v → Q x e → Q y e →
      sx_quiet Q f u → sx_quiet Q f v → SameRow Q x y := by
    intro x y u w xu yw xe ye fu fw
    obtain ⟨a,V,k,ea,s⟩ := turn x u xu xe
    obtain ⟨b,l,eb⟩ := s fu y w yw ye fw
    exact pmx_project r xe ye (upgrade _ _ _ k) k.1 ea l.1 eb
  have joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x →
      sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
    intro x y ex fx ey fy
    obtain ⟨a,ax⟩ := step.1.2.1 x
    obtain ⟨b,by'⟩ := step.1.2.1 y
    have contact := (pmx_contact sym step q).2
    exact pmx_row sym step.1 ax by'
      (proj a b x y ax by' ((contact _ _ ax).mpr ex) ((contact _ _ by').mpr ey) fx fy)
  intro axes
  apply pmx_fixed sym step loc q joint axes
  intro fixed
  have ne := pmx_live sym step
  have line (z : X) (rz : Radial Q e z) : z=e := by
    obtain ⟨_,_,p,ez⟩ := axes _ rz
    exact (rz.resolve_right (fun h => ne fun t et =>
      h ⟨t,et,(fixed _ _ p _ ez t).mp et⟩)).symm
  have row (z : X) (al : Aligned Q e z) : SameRow Q e z := by
    obtain ⟨b,rb,r⟩ := al
    exact line _ rb ▸ r
  have weak := lc_weak sym axes loc
  have back := lc_reverse sym axes weak q
  have pt : ¬¬ ∃ y, sx_quiet Q e y ∧ sx_quiet Q f y := by
    intro bad
    obtain ⟨a,r,ea⟩ := (pmx_decide sym step q e).resolve_right (fun s => bad ⟨e,s,back⟩)
    have off : ¬ Aligned Q e f := fun al =>
      lc_along sym axes weak (total_aligned_flip al) q a r ea
    have fa := lc_along sym axes weak (show Aligned Q e a from ⟨a,r,fun _ => Iff.rfl⟩) back
    exact pmx_common sym step weak axes q off (sym _ _ ea) fa (fun y ey fy => bad ⟨y,ey,fy⟩)
  apply pt
  rintro ⟨z,ez,fz⟩
  apply weak z
  rintro ⟨a,B,b,za,ea⟩
  have toE {T : X → X → Prop} {x a : X} (t : Bridge Q Q T)
      (xa : T x a) (ea : Aligned Q e a) : ∃ S, Bridge Q Q S ∧ S x e := by
    obtain ⟨S,s,fill⟩ := ex_bridge sym t
    exact ⟨S,s,fill x a e xa (fun i => (row a ea i).symm)⟩
  have mid {w} (we : Q w e) : ∃ S, Bridge Q Q S ∧ S w e := by
    obtain ⟨a,T,t,wa,ea⟩ := loc w we
    exact toE t wa ea
  have all : ∀ x, ∃ T, Bridge Q Q T ∧ T x e := by
    intro x
    rcases pmx_decide sym step q x with ⟨k,rk,xk⟩|qx
    · exact mid (line _ rk ▸ xk)
    obtain ⟨y,xy⟩ := v.left x
    rcases pmx_decide sym step q y with ⟨k,rk,yk⟩|qy
    · obtain ⟨S,s,ye⟩ := mid (line _ rk ▸ yk)
      exact ⟨_,rr_compose v s,y,xy,ye⟩
    have eq := joint z x ez fz qx (rr_quiet v.flip d.1 xy qy)
    obtain ⟨S,s,ze⟩ := toE b za ea
    obtain ⟨T,t,fill⟩ := ex_bridge sym s.flip
    exact ⟨Reverse T,t.flip,fill e z x ze eq⟩
  have test : pmr_binary Q e := by
    obtain ⟨i,ie⟩ := (pmx_contact sym step q).1
    refine ⟨fun i ri => row i ⟨_,ri,fun _ => Iff.rfl⟩,⟨i,f,ie,q e (.inl rfl)⟩,?_⟩
    intro w
    rcases pmx_decide sym step q w with ⟨k,rk,wk⟩|off
    · exact .inl (line _ rk ▸ wk)
    exact .inr (off e (.inl rfl))
  have bin (x : X) : pmr_binary Q x := by
    obtain ⟨T,t,xe⟩ := all x
    exact pmr_bridge test t xe
  apply pmr_independent sym step q bin all joint ez fz
  rintro ⟨W,w,l⟩
  exact cpx_partial sym ⟨pmr_parallel sym bin step.1,step.2⟩ loc q v d.1
    (fun _ _ => pmr_binary_project sym step q bin joint w l) axes

end

/-! ## ReturnMotionCompact -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a d h z : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- The designated exception is distinct from the reference and
their rows are disjoint. The statement uses no phase, recurrence or test on products. -/
theorem pmr_exception (h : pmx_base Q e o M) :
    e≠o ∧ (¬ ∃ z, Q e z ∧ Q o z) ∧ (¬ ∃ P R, sc_pair Q P R ∧ P e o) ∧
    rb_still Q o := by
  apply cf_exception (pmr_partial h)
  obtain ⟨sym,step,f,D,q,d,r,_⟩ := h
  have out := ge_off sym (pmv_live d (pmx_live sym step)) q
  intro a ra
  rcases pmv_axis r a ra with eq|⟨H,J,p,ea⟩
  · exact .inl eq
  exact .inr ⟨H,J,pmv_reflect sym (pmv_axis r) out p,ea⟩

end

/-! ## ReturnUnitProcess -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {G H J T : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Only the transverse turn is tested by running return trials.
For the simultaneous motions the only test concerns two of them
together and a single common incidence. -/
def uc_process (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  uc_base Q e o M ∧
    ∀ D H, sc_pair Q D D → sc_pair Q H H → co_overlap Q D H

theorem uc_units (g : uc_process Q e o G) :
    ∀ D H, sc_pair Q D D → sc_pair Q H H → rs_natural Q D H := by
  intro D H d h
  have st := uc_stage g.1
  obtain ⟨_,_,_,_,_,trial⟩ := g.1.2.2.2.2
  have out := co_outside st.1 trial (mt_ne g.1.2.1 (g.1.2.2.1 e (.inl rfl)))
  intro x y u v t xu xy yt uv
  exact co_natural st.1 st.2.1 (ex_live_e st.1 g.1.2.1) st.2.2.2.2 out
    g.1.2.2.2.1 ⟨d.1.1,d.1.2.1,fun a b => d.2.2 a b⟩ h (g.2 D H d h) xu xy yt uv

theorem uc_transfer (d : Bridge Q R F)
    (test : ∀ D M, sc_pair Q D D → sc_pair Q M M → rs_natural Q D M) :
    ∀ D M, sc_pair R D D → sc_pair R M M → rs_natural R D M := by
  intro D M h m x y u v t xu xy yt uv
  obtain ⟨a,ax⟩ := d.right x
  obtain ⟨b,by'⟩ := d.right y
  obtain ⟨c,cu⟩ := d.right u
  obtain ⟨i,iv⟩ := d.right v
  obtain ⟨j,jt⟩ := d.right t
  exact (ir_push_row d jt iv).mp (test _ _ (ir_pair d.flip h) (ir_pair d.flip m)
    (x:=a) (y:=b) (u:=c) ⟨_,_,ax,cu,xu⟩ ⟨_,_,ax,by',xy⟩ ⟨_,_,by',jt,yt⟩ ⟨_,_,cu,iv,uv⟩)

/-- The recovered scalar multiplication commutes on any separated
presentation of the same geometry. -/
theorem uc_scalar (g : uc_process Q e o G) (d : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a b, SameRow R a b → a=b)
    (p : Spine R E I O) (anc : Anchor R E) : Abelian R E I :=
  uc_commute p anc (rs_orbit_map d de dz sep (uc_initial g.1)) sep
    (fun _ r => uc_roots g.1 d de dz sep p r) (uc_transfer d (uc_units g))

/-- On a chart, compare the products at E and propagate equality of
those readings without building a kernel or a returned table. -/
theorem uc_order (p : Spine Q e f o) (ax : ct_axis Q e o) (ab : Abelian Q e f)
    (d : sc_pair Q D T) (h : sc_pair Q H J) : rs_natural Q D H := by
  obtain ⟨a,ea⟩ := d.1.1 e
  obtain ⟨b,eb⟩ := h.1.1 e
  obtain ⟨u,bu⟩ := d.1.1 b
  obtain ⟨v,av⟩ := h.1.1 a
  have ra := (p.aligned_axis _).mp (d.1.aligned ea)
  have rb := (p.aligned_axis _).mp (h.1.aligned eb)
  obtain rfl := p.incidence.rays.single (ab (sc_product p d ea rb bu)) (sc_product p h eb ra av)
  have ne : e≠o := fun eq => p.unit (eq.symm ▸ p.origin)
  intro x y r s t xr xy yt rs
  exact ct_faithful (fun _ _ => p.symmetric) p.unit ne ax (sc_join h d) (sc_join d h)
    ⟨b,eb,bu⟩ ⟨a,ea,av⟩ (fun _ => Iff.rfl) ⟨y,xy,yt⟩ ⟨r,xr,rs⟩

/-- Pull the equality of product orders back to the original rows. -/
theorem uc_pull (g : uc_base Q e o G) (b : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a c, SameRow R a c → a=c)
    (p : Spine R E I O) (ab : Abelian R E I)
    (d : sc_pair Q D T) (h : sc_pair Q H J) : rs_natural Q D H := by
  have ax := rs_orbit_map b de dz sep (uc_initial g)
  intro x y u v t xu xy yt uv
  obtain ⟨a,xa⟩ := b.left x
  obtain ⟨l,yl⟩ := b.left y
  obtain ⟨c,uc⟩ := b.left u
  obtain ⟨w,vw⟩ := b.left v
  obtain ⟨z,tz⟩ := b.left t
  exact (ir_push_row b tz vw).mpr
    (uc_order p ax ab (ir_pair b d) (ir_pair b h)
      (x:=a) (y:=l) (u:=c) ⟨_,_,xa,uc,xu⟩ ⟨_,_,xa,yl,xy⟩
        ⟨_,_,yl,tz,yt⟩ ⟨_,_,uc,vw,uv⟩)

end

/-! ## ReturnUnitCentral -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h j l x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Involutivity up to rows passes through a presentation with repeated
labels. The middle two representatives need not be identical. -/
theorem uc_push_twice (b : Bridge Q R F) (d : sc_pair Q D D)
    (sq : ∀ x y z, D x y → D y z → SameRow Q x z) :
    ∀ a c v, ir_push F D a c → ir_push F D c v → SameRow R a v := by
  rintro a c v ⟨x,y,xa,yc,xy⟩ ⟨u,z,uc,zv,uz⟩
  obtain ⟨w,yw⟩ := d.1.1 y
  have yu := (ir_push_row b yc uc).mpr (fun _ => Iff.rfl)
  have wz := (ge_rows d yw uz).mp yu
  exact (ir_push_row b xa zv).mp (fun t => (sq _ _ _ xy yw t).trans (wz t))

/-- A sign on the separated chart commutes with every paired line
action. The base is sufficient, even before the unitary product test. -/
theorem uc_central (g : uc_base Q e o M) (d : sc_pair Q D D)
    (sq : ∀ x y z, D x y → D y z → SameRow Q x z)
    (h : sc_pair Q H J) : rs_natural Q D H := by
  obtain ⟨Y,R,F,E,I,O,b,sep,_,de,dz,p,_⟩ := uc_plane g
  have ax := rs_orbit_map b de dz sep (uc_initial g)
  intro x y u v t xu xy yt uv
  obtain ⟨a,xa⟩ := b.left x
  obtain ⟨l,yl⟩ := b.left y
  obtain ⟨c,uc⟩ := b.left u
  obtain ⟨w,vw⟩ := b.left v
  obtain ⟨z,tz⟩ := b.left t
  exact (ir_push_row b tz vw).mpr
    (uc_sign_motion p ax sep (ir_pair b d) (uc_push_twice b d sq) (ir_pair b h)
      (x:=a) (y:=l) (u:=c) ⟨_,_,xa,uc,xu⟩ ⟨_,_,xa,yl,xy⟩
        ⟨_,_,yl,tz,yt⟩ ⟨_,_,uc,vw,uv⟩)

/-- Changing polarity leaves the simultaneous line motions unchanged.
This conclusion does not use the pairwise order test on either face. -/
theorem uc_same_actions (sym : ∀ x y, Q x y → Q y x)
    (d : sc_pair Q D D) (g : uc_base (ProbeHit Q D) e o M) :
    sc_pair Q H H ↔ sc_pair (ProbeHit Q D) H H := by
  have key {J : X → X → Prop} (p : sc_pair (ProbeHit Q D) H J) :
      sc_pair Q H H ↔ sc_pair (ProbeHit Q D) H H :=
    uc_column_iff sym d (uc_central g (uc_column sym d)
      (fun _ _ _ xy yz => uc_twice sym d g.1 xy yz) p)
  constructor
  · intro h
    obtain ⟨_,p⟩ := uc_conjugate sym d h
    exact (key p).mp h
  exact fun h => (key h).mpr h

/-- One can perform every product test on the original incidence
without choosing any marks, displacement, or polarity for the test. -/
theorem uc_before (sym : ∀ x y, Q x y → Q y x)
    (d : sc_pair Q D D) (g : uc_base (ProbeHit Q D) e o M) :
    (∀ H J, sc_pair Q H H → sc_pair Q J J → co_overlap Q H J) ↔
      uc_process (ProbeHit Q D) e o M := by
  constructor
  · intro test
    refine ⟨g,?_⟩
    intro H J h j
    exact (uc_common d).mp (test H J ((uc_same_actions sym d g).mpr h)
      ((uc_same_actions sym d g).mpr j))
  intro t H J h j
  exact (uc_common d).mpr (t.2 H J ((uc_same_actions sym d g).mp h)
    ((uc_same_actions sym d g).mp j))

end

/-! ## ReturnProdLabCross -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h j k l x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {G H J P T : X → X → Prop}

/-- Two possibly different simultaneous motions return every row in both
orders if one composite repeats one positive comparison. -/
theorem pl_cycle (g : uc_base Q e o G) (p : sc_pair Q P P) (j : sc_pair Q J J)
    (xy : P x y) (yz : J y z) (xt : Q x t) (zt : Q z t) :
    (∀ {a b c}, P a b → J b c → SameRow Q a c) ∧
    (∀ {a b c}, J a b → P b c → SameRow Q a c) := by
  have st := uc_stage g
  obtain ⟨_,_,_,_,_,trial⟩ := g.2.2.2.2
  have out := co_outside st.1 trial (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
  have twice := sc_join p j
  have xz : Chain P J x z := ⟨y,xy,yz⟩
  have eq := ge_touch (ge_same_direction (sc_refl Q) twice rfl xz) xt zt
  have all : ∀ {a b c}, P a b → J b c → SameRow Q a c :=
    fun ab bc => co_faithful st.1 st.2.1 (ex_live_e st.1 g.2.1) st.2.2.2.2 out
      g.2.2.2.1 (sc_refl Q) twice (fun zero => zero t xt) rfl xz eq rfl ⟨_,ab,bc⟩
  refine ⟨all,?_⟩
  intro a b c ab bc
  obtain ⟨w,cw⟩ := j.1.1 c
  exact (ge_rows j ab cw).mpr (all bc cw)

/-- If the crossing repeats with the transported action reversed both
times, two crossings of D still restore the original sense of H. -/
theorem pl_back (g : uc_base Q e o G) (d : sc_pair Q D D) (h : sc_pair Q H H)
    (j : sc_pair Q J J)
    (step : ∀ {a b c u v}, D a b → H b c → H u a → D u v → J c v)
    (inv : ∀ a b c, J a b → J b c → SameRow Q a c) :
    rs_natural Q (Chain D D) H := by
  rintro x y u v t ⟨a,xa,au⟩ xy ⟨b,yb,bt⟩ uv
  obtain ⟨c,ca⟩ := h.1.2.1 a
  obtain ⟨k,ck⟩ := d.1.1 c
  obtain ⟨l,bl⟩ := h.1.1 b
  have la := step yb bl xy xa
  have vk := step au uv ca ck
  obtain ⟨w,cw⟩ := j.1.1 c
  obtain ⟨r,wr⟩ := h.1.1 w
  obtain ⟨s,as'⟩ := j.1.1 a
  have wb := (ge_rows h wr bl).mpr (fun k =>
    ((uc_central g j inv h cw ca as' wr k).symm.trans (inv _ _ _ la as' k).symm))
  obtain ⟨q,kq⟩ := j.1.1 k
  obtain ⟨p,wp⟩ := d.1.1 w
  exact fun z => ((ge_rows d wp bt).mp wb z).symm.trans
    (((uc_central g j inv d cw ck kq wp z).symm).trans (inv _ _ _ vk kq z).symm)

/-- When the direction changes between passes the transported relation
conjugates H to its inverse. -/
theorem pl_alternate (h : sc_pair Q H H) (q : sc_pair Q T T)
    (rev : ∀ {a b c u v}, H a u → T a b → T u c → H c v → SameRow Q b v) :
    rs_natural Q (Chain T T) H := by
  rintro x y u v t ⟨a,xa,au⟩ xy ⟨b,yb,bt⟩ uv
  obtain ⟨c,bc⟩ := h.1.1 b
  obtain ⟨w,cw⟩ := q.1.1 c
  obtain ⟨s,ws⟩ := h.1.1 w
  have wv := (ge_rows h ws uv).mp ((ge_rows q cw au).mp
    (fun k => (rev xy xa yb bc k).symm))
  exact fun k => (rev bc bt cw ws k).trans (wv k)

end

/-! ## ReturnUnitRestore -/
section
open NativeIncidencePlane (Plus)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b d h k m x y z w u v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {G H J T : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Even two different paired actions, neither necessarily simultaneous,
now agree in both product orders at every input, up to repeated names. -/
theorem uc_pairs (g : uc_process Q e o G) (d : sc_pair Q D T) (p : sc_pair Q H J)
    (a : Chain H D x y) (b : Chain D H x z) : SameRow Q y z := by
  obtain ⟨Y,R,F,E,I,O,b',sep,_,de,dz,s,anc⟩ := uc_plane g.1
  have ab : Abelian R E I := fun h => uc_scalar g b' de dz sep s anc h
  obtain ⟨u,xu,uy⟩ := a
  obtain ⟨v,xv,vz⟩ := b
  exact uc_pull g.1 b' de dz sep s ab d p xv xu uy vz

/-- A single shared comparison on the two composite paths is equivalent
to one edge surviving opposite orders. No chart is needed. -/
theorem uc_edges : uc_process Q e o G ↔ uc_base Q e o G ∧ rs_test Q := by
  apply and_congr Iff.rfl
  constructor
  · intro h M D m d
    exact co_cancel ⟨d.1.1,d.1.2.1,fun a b => d.2.2 a b⟩ m (h D M d m)
  intro h D M d m
  exact co_expand ⟨d.1.1,d.1.2.1,fun a b => d.2.2 a b⟩ m (h M D m d)

/-- On any separated chart provided by the base, product commutation
is exactly the remaining test. -/
theorem uc_chart_iff (g : uc_base Q e o G) (d : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a b, SameRow R a b → a=b)
    (p : Spine R E I O) (anc : Anchor R E) :
    rs_test Q ↔ Abelian R E I := by
  constructor
  · intro test x y z h
    exact uc_scalar (uc_edges.mpr ⟨g,test⟩) d de dz sep p anc h
  intro ab
  intro M D m a
  have b : Bridge Q Q D := ⟨a.1.1,a.1.2.1,fun x y => a.2.2 x y⟩
  obtain ⟨_,_,_,_,_,trial⟩ := g.2.2.2.2
  obtain ⟨_,_,_,_,ek,_⟩ := co_ref trial (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
  exact co_cancel b m (co_of_natural b m (uc_pull g d de dz sep p ab a m) ek)

/-- Before the final check one already has a chart with all the scalar
roots. On it the last check is equivalent to skew commutation alone. -/
theorem uc_skew_iff (g : uc_base Q e o G) (d : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a b, SameRow R a b → a=b)
    (p : Spine R E I O) (anc : Anchor R E) :
    rs_test Q ↔ ∀ {x a y b}, Adjoint R E I x a → Plus R E I x a O →
      Adjoint R E I y b → Plus R E I y b O → CommutesAt R E I x y := by
  constructor
  · intro test x a y b h z k w
    obtain ⟨_,xy⟩ := p.product h.radial k.radial
    exact ⟨_,xy,(uc_chart_iff g d de dz sep p anc).mp test xy⟩
  intro sk
  apply (uc_chart_iff g d de dz sep p anc).mpr
  exact uc_abelian p (uc_mixed p (fun _ xx => uc_roots g d de dz sep p xx.1) sk) sk

end

/-! ## ReturnSquareTest -/
section
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {G H T : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Two Cayley readings suffice. Doubling the second reading and
subtracting the first gives 3x. -/
theorem sq_skew (p : Spine Q e f o) (anc : Anchor Q e) (rt : Radial Q e t)
    (test : ∀ {c u}, UnitFactor Q e f c → Times Q e f c c u → CommutesAt Q e f t u)
    (ax : Adjoint Q e f x y) (xy : Plus Q e f x y o) : CommutesAt Q e f t x := by
  rcases p.split ax.radial with z|nx
  · obtain rfl := p.pin z
    exact ⟨_,p.times_zero_right rt,p.times_zero_left rt⟩
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨d,two⟩ := ops.sum_exists p.origin re re
  obtain ⟨l,three⟩ := ops.sum_exists p.origin two.1 re
  obtain ⟨b,dx⟩ := p.product two.1 ax.radial
  obtain ⟨j,lx⟩ := p.product three.1 ax.radial
  have xx := p.right_dist two (p.unit_left ax.radial) (p.unit_left ax.radial) dx
  have bx := p.right_dist three dx (p.unit_left ax.radial) lx
  obtain ⟨c,yy⟩ := ops.sum_exists p.origin ax.1 ax.1
  have bc := ax.add p ax xx yy
  have zero := p.plus_medial xx yy xy xy (ops.plus_zero (zero_axis p.origin) p.origin)
  have nb : ¬ Origin Q b := fun z => nx (p.double_zero ⟨b,z,xx⟩)
  obtain ⟨k,rk,kb,_⟩ := p.divide_right xx.1 nb re
  obtain ⟨i,kk⟩ := ops.sum_exists p.origin rk rk
  obtain ⟨_,kx⟩ := p.product rk ax.radial
  obtain ⟨_,ix⟩ := p.product kk.1 ax.radial
  have ix : Times Q e f i x e := ops.single p.origin (p.right_dist kk kx kx ix) (p.left_dist xx kx kx kb) ▸ ix
  obtain ⟨s,xi⟩ := ops.sum_exists p.origin ax.radial kk.1
  obtain ⟨r,bk⟩ := ops.sum_exists p.origin xx.1 rk
  have s1 := sq_decode p rt test ax xy nx ix xi
  have s2 := sq_decode p rt test bc zero nb kb bk
  obtain ⟨_,bb⟩ := ops.sum_exists p.origin xx.1 xx.1
  obtain ⟨_,wi⟩ := ops.sum_exists p.origin bb.1 kk.1
  have rr := p.plus_medial bk bk bb kk wi
  have jx := add_chain p xx (ops.commute p.origin bx) bb
  have js := add_chain p (ops.commute p.origin jx) xi wi
  have tj := commute_remainder p (ops.commute p.origin js) s1 (cayley_sum p rr s2 s2)
  have one : CommutesAt Q e f t e := ⟨_,p.unit_right rt,p.unit_left rt⟩
  exact commute_factor p (sq_three p anc two three) lx
    (cayley_sum p three (cayley_sum p two one one) one) tj

/-- Apply the two readings in each slot. -/
theorem sq_both (p : Spine Q e f o) (anc : Anchor Q e)
    (test : ∀ {c u d v}, UnitFactor Q e f c → Times Q e f c c u →
      UnitFactor Q e f d → Times Q e f d d v → CommutesAt Q e f u v)
    (ax : Adjoint Q e f x a) (xa : Plus Q e f x a o)
    (by' : Adjoint Q e f y b) (yb : Plus Q e f y b o) : CommutesAt Q e f x y := by
  refine sq_skew p anc ax.radial ?_ by' yb
  intro c u unit cc
  obtain ⟨_,ux,xu⟩ := sq_skew p anc (product_axis cc) (fun d dd => test unit cc d dd) ax xa
  exact ⟨_,xu,ux⟩

/-- Compare only doubled paths. The intermediate names are arbitrary. -/
theorem sq_transfer (b : Bridge Q R F)
    (test : ∀ D H, sc_pair Q D D → sc_pair Q H H →
      rs_natural Q (Chain D D) (Chain H H)) :
    ∀ D H, sc_pair R D D → sc_pair R H H →
      rs_natural R (Chain D D) (Chain H H) := by
  have twice {D : Y → Y → Prop} {a c : X} {x z : Y} (ax : F a x) (cz : F c z)
      (run : Chain D D x z) : Chain (ir_push (Reverse F) D) (ir_push (Reverse F) D) a c := by
    obtain ⟨y,xy,yz⟩ := run
    obtain ⟨i,iy⟩ := b.right y
    exact ⟨i,⟨_,_,ax,iy,xy⟩,⟨_,_,iy,cz,yz⟩⟩
  intro D H d h x y u v t xu xy yt uv
  obtain ⟨a,ax⟩ := b.right x
  obtain ⟨l,ly⟩ := b.right y
  obtain ⟨c,cu⟩ := b.right u
  obtain ⟨i,iv⟩ := b.right v
  obtain ⟨j,jt⟩ := b.right t
  exact (ir_push_row b jt iv).mp (test _ _ (ir_pair b.flip d) (ir_pair b.flip h)
    (twice ax cu xu) (twice ax ly xy) (twice ly jt yt) (twice cu iv uv))

theorem sq_product (p : Spine Q e f o) (anc : Anchor Q e) (ax : ct_axis Q e o)
    (sep : ∀ x y, SameRow Q x y → x=y)
    (test : ∀ D H, sc_pair Q D D → sc_pair Q H H →
      rs_natural Q (Chain D D) (Chain H H))
    {c u d v : X} (a : UnitFactor Q e f c) (cc : Times Q e f c c u)
    (b : UnitFactor Q e f d) (dd : Times Q e f d d v) :
    CommutesAt Q e f u v := by
  obtain ⟨D,L,ec⟩ := rs_common p anc ax a
  obtain ⟨H,T,ed⟩ := rs_common p anc ax b
  obtain ⟨_,cu⟩ := L.1.1 c
  obtain ⟨_,dv⟩ := T.1.1 d
  have eu : Chain D D e u := ⟨_,ec,p.incidence.rays.single (sc_product p L ec a.radial cu) cc ▸ cu⟩
  have ev : Chain H H e v := ⟨_,ed,p.incidence.rays.single (sc_product p T ed b.radial dv) dd ▸ dv⟩
  obtain ⟨_,vu⟩ := (sc_join L L).1.1 v
  obtain ⟨_,uv⟩ := (sc_join T T).1.1 u
  obtain rfl := sep _ _ (test D H L T eu ev vu uv)
  exact ⟨_,sc_product p (sc_join L L) eu (product_axis dd) vu,
    sc_product p (sc_join T T) ev (product_axis cc) uv⟩

/-- Restrict the simultaneous test to squares, with no hypothesis
that a simultaneous motion itself possesses a simultaneous root. -/
theorem sq_units (g : uc_base Q e o G)
    (test : ∀ D H, sc_pair Q D D → sc_pair Q H H →
      co_overlap Q (Chain D D) (Chain H H)) : uc_process Q e o G := by
  have st := uc_stage g
  obtain ⟨_,_,_,_,_,trial⟩ := g.2.2.2.2
  have out := co_outside st.1 trial (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
  have natural : ∀ D H, sc_pair Q D D → sc_pair Q H H →
      rs_natural Q (Chain D D) (Chain H H) := by
    intro D H d h x y u v t xu xy yt uv
    have s := sc_join d d
    exact co_natural st.1 st.2.1 (ex_live_e st.1 g.2.1) st.2.2.2.2 out
      g.2.2.2.1 ⟨s.1.1,s.1.2.1,fun a b => s.2.2 a b⟩ (sc_join h h)
      (test D H d h) xu xy yt uv
  obtain ⟨Y,R,F,E,I,O,b,sep,_,de,dz,p,anc⟩ := uc_plane g
  have ax := rs_orbit_map b de dz sep (uc_initial g)
  apply uc_edges.mpr
  refine ⟨g,(uc_skew_iff g b de dz sep p anc).mpr ?_⟩
  intro x a y k i z j w
  exact sq_both p anc (fun u uu v vv => sq_product p anc ax sep
    (sq_transfer b natural) u uu v vv) i z j w

end

/-! ## ReturnSquareReturn -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h j k l x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {A G H J : X → X → Prop}

/-- For a simultaneous motion it is enough to observe a single
positive comparison again after two iterations. -/
theorem sq_recurrence (g : uc_base Q e o G) (j : sc_pair Q J J)
    (run : ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) :
    ∀ a b c, J a b → J b c → SameRow Q a c := by
  obtain ⟨x,y,z,t,xy,yz,xt,zt⟩ := run
  have st := uc_stage g
  obtain ⟨_,_,_,_,_,trial⟩ := g.2.2.2.2
  have out := co_outside st.1 trial (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
  have twice := sc_join j j
  have xz : Chain J J x z := ⟨y,xy,yz⟩
  have eq := ge_touch (ge_same_direction (sc_refl Q) twice rfl xz) xt zt
  intro a b c ab bc
  exact co_faithful st.1 st.2.1 (ex_live_e st.1 g.2.1) st.2.2.2.2 out
    g.2.2.2.1 (sc_refl Q) twice (fun zero => zero t xt) rfl xz eq rfl ⟨b,ab,bc⟩

/-- The commutator J takes the endpoint of D,H to that of H,D.
If J is involutive, then J commutes with D. Crossing two occurrences
of D thus cancels both occurrences of J. -/
theorem sq_cross (g : uc_base Q e o G) (d : sc_pair Q D D) (h : sc_pair Q H H)
    (run : let J := Chain (Reverse (Chain D H)) (Chain H D)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) :
    rs_natural Q (Chain D D) H := by
  let J := Chain (Reverse (Chain D H)) (Chain H D)
  have j : sc_pair Q J J := sc_join (rb_shift_back (sc_join d h)) (sc_join h d)
  have inv := sq_recurrence g j run
  rintro x y u v t ⟨a,xa,au⟩ xy ⟨b,yb,bt⟩ uv
  obtain ⟨c,ac⟩ := h.1.1 a
  obtain ⟨k,ck⟩ := d.1.1 c
  have cb : J c b := ⟨x,⟨a,xa,ac⟩,⟨y,xy,yb⟩⟩
  have vk : J v k := ⟨a,⟨u,au,uv⟩,⟨c,ac,ck⟩⟩
  obtain ⟨l,kl⟩ := j.1.1 k
  exact fun w => ((uc_central g j inv d cb ck kl bt w).symm.trans (inv _ _ _ vk kl w).symm)

/-- Recurrence of the commutator forces the full product test.
The converse recovers a common probe at every occupied row. -/
theorem sq_loops (g : uc_base Q e o G) :
    (∀ D H, sc_pair Q D D → sc_pair Q H H →
      let J := Chain (Reverse (Chain D H)) (Chain H D)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ↔
      uc_process Q e o G := by
  obtain ⟨_,_,_,_,_,trial⟩ := g.2.2.2.2
  obtain ⟨_,_,_,_,ek,_⟩ := co_ref trial (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
  constructor
  · intro test
    apply sq_units g
    intro D H d h
    have a : rs_natural Q (Chain D D) H := by
      intro x y u v t xu xy yt uv
      exact sq_cross g d h (test D H d h) xu xy yt uv
    have s := sc_join d d
    have b : Bridge Q Q (Chain D D) := ⟨s.1.1,s.1.2.1,fun u v => s.2.2 u v⟩
    exact co_of_natural b (sc_join h h) (rs_compose b h a a) ek
  intro result D H d h
  let J := Chain (Reverse (Chain D H)) (Chain H D)
  have j : sc_pair Q J J := sc_join (rb_shift_back (sc_join d h)) (sc_join h d)
  have row : ∀ {x y}, J x y → SameRow Q y x := by
    rintro x y ⟨z,⟨u,zu,ux⟩,v,zv,vy⟩
    exact uc_units result D H d h zu zv vy ux
  obtain ⟨a,ea⟩ := j.1.1 e
  obtain ⟨b,ab⟩ := j.1.1 a
  exact ⟨e,a,b,_,ea,ab,ek,(row ab _).mpr ((row ea _).mpr ek)⟩

/-- The test is made on the original incidence, with no prescribed
unit, polarity or displacement for the commutator. -/
theorem sq_return (h : cf_frame Q e o M) :
    (∀ D H, sc_pair Q D D → sc_pair Q H H →
      let J := Chain (Reverse (Chain D H)) (Chain H D)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ↔
    (∀ D H, sc_pair Q D D → sc_pair Q H H → co_overlap Q D H) := by
  obtain ⟨sym,A,N,a,b⟩ := cf_marked.mp ⟨M,h⟩
  apply Iff.trans _ (uc_before sym a b).symm
  apply Iff.trans _ (sq_loops b)
  constructor
  · intro test D H d l
    obtain ⟨x,y,z,t,xy,yz,xt,zt⟩ := test D H ((uc_same_actions sym a b).mpr d)
      ((uc_same_actions sym a b).mpr l)
    obtain ⟨s,st⟩ := a.1.2.1 t
    exact ⟨x,y,z,s,xy,yz,⟨t,st,xt⟩,⟨t,st,zt⟩⟩
  intro test D H d l
  obtain ⟨x,y,z,t,xy,yz,⟨u,tu,xu⟩,⟨v,tv,zv⟩⟩ := test D H ((uc_same_actions sym a b).mp d)
    ((uc_same_actions sym a b).mp l)
  obtain ⟨w,wz⟩ := a.1.2.1 z
  exact ⟨x,y,z,u,xy,yz,xu,(a.2.2 wz tu).mp ((a.2.2 wz tv).mpr zv)⟩

end

/-! ## ReturnOrbitCriteria -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o h x y z t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J : X → X → Prop}

/-- J relates the endpoints of the two product orders. One positive
comparison needs to recur after two applications of J. -/
def oc_datum (Q : X → X → Prop) :=
  (∀ D H, sc_pair Q D D → sc_pair Q H H →
    let J := fun x y => ∃ z, Chain D H z x ∧ Chain H D z y
    ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧
  ∃ e o M, oc_frame Q e o M

/-- The recurrence recovers the previous product condition on Q. -/
theorem oc_products (h : oc_frame Q e o M) :
    (∀ D H, sc_pair Q D D → sc_pair Q H H →
    let J := fun x y => ∃ z, Chain D H z x ∧ Chain H D z y
    ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ↔
    (∀ D H, sc_pair Q D D → sc_pair Q H H → co_overlap Q D H) :=
  sq_return (oc_forward h)

theorem oc_exact : oc_datum Q ↔ cf_datum Q := by
  constructor
  · rintro ⟨test,e,o,M,h⟩
    exact ⟨(oc_products h).mp test,e,o,M,oc_forward h⟩
  rintro ⟨test,e,o,M,h⟩
  exact ⟨(sq_return h).mpr test,e,o,M,oc_backward h⟩

end

/-! ## ReturnProdLabCases -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h i j k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {B G H J T U V : X → X → Prop}

/-- A contact after two independent choices gives one of two laws.
Equal senses imply commutation with D squared. Different senses
imply that the transported motion reverses H. -/
theorem pl_cases (g : uc_base Q e o G) (d : sc_pair Q D D) (h : sc_pair Q H H)
    (test : let T := ir_push D H
      let J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) :
    rs_natural Q (Chain D D) H ∨
      ∀ {a b c u v}, H a u → ir_push D H a b → ir_push D H u c → H c v → SameRow Q b v := by
  let T := ir_push D H
  let U := Chain (Reverse H) T
  let V := Chain (Reverse H) (Reverse T)
  have B : Bridge Q Q D := ⟨d.1.1,d.1.2.1,fun u v => d.2.2 u v⟩
  have q : sc_pair Q T T := ir_pair B h
  have s : sc_pair Q U U := sc_join (rb_shift_back h) q
  have r : sc_pair Q V V := sc_join (rb_shift_back h) (rb_shift_back q)
  have alt (flip : ∀ {x y z}, V x y → U y z → SameRow Q x z) :
      ∀ {a b c u v}, H a u → T a b → T u c → H c v → SameRow Q b v := by
    intro a b c u v au ab uc cv k
    exact (flip (x:=v) (y:=u) (z:=b) ⟨c,cv,uc⟩ ⟨a,au,ab⟩ k).symm
  obtain ⟨x,y,z,t,⟨a,ax,l⟩,⟨b,by',m⟩,xt,zt⟩ := test
  rcases l with ay|ya <;> rcases m with bz|zb
  · obtain ⟨c,w,ca,wy,cw⟩ := ay
    obtain ⟨i,j,ib,jz,ij⟩ := bz
    exact .inl (sq_cross g d h ⟨x,y,z,t,
      ⟨c,⟨a,ca,ax⟩,w,cw,wy⟩,⟨i,⟨b,ib,by'⟩,j,ij,jz⟩,xt,zt⟩)
  · exact .inr (alt (pl_cycle g s r (y:=y) ⟨a,ax,ay⟩ ⟨b,by',zb⟩ xt zt).2)
  · exact .inr (alt (pl_cycle g r s (y:=y) ⟨a,ax,ya⟩ ⟨b,by',bz⟩ xt zt).1)
  · exact .inl (pl_back g d h r (fun ab bc sa sv => ⟨_,bc,_,_,sv,ab,sa⟩)
      (sq_recurrence g r ⟨x,y,z,t,⟨a,ax,ya⟩,⟨b,by',zb⟩,xt,zt⟩))

/-- Every transported double step factors through a double step
of the transported action, even when names repeat. -/
theorem pl_doubled (d : sc_pair Q D D)
    (ord : rs_natural Q (Chain (ir_push D H) (ir_push D H)) H) :
    rs_natural Q (ir_push D (Chain H H)) H := by
  have twice : ∀ {a c}, ir_push D (Chain H H) a c →
      Chain (ir_push D H) (ir_push D H) a c := by
    rintro a c ⟨x,y,xa,yc,z,xz,zy⟩
    obtain ⟨w,zw⟩ := d.1.1 z
    exact ⟨w,⟨x,z,xa,zw,xz⟩,⟨z,y,zw,yc,zy⟩⟩
  intro a b u v t au ab bt uv
  exact ord (twice au) ab (twice bt) uv

/-- When a relation both commutes with and inverts H, H is an
involution on rows. -/
theorem pl_tie (h : sc_pair Q H H) (q : sc_pair Q T T)
    (ord : rs_natural Q T H)
    (rev : ∀ {a b c u v}, H a u → T a b → T u c → H c v → SameRow Q b v) :
    ∀ x y z, H x y → H y z → SameRow Q x z := by
  intro x y z xy yz
  obtain ⟨a,xa⟩ := q.1.1 x
  obtain ⟨b,yb⟩ := q.1.1 y
  obtain ⟨c,zc⟩ := q.1.1 z
  obtain ⟨u,bu⟩ := h.1.1 b
  exact (ge_rows q xa zc).mpr (fun k => (rev xy xa yb bu k).trans (ord yb yz zc bu k).symm)

end

/-! ## ReturnProdLabReturn -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o a b d h i j k l x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {A B G H J T : X → X → Prop}

/-- Run the comparison also with H squared. If the sense changes
both times, the transported square both commutes with and inverts
H squared. Its involutivity then settles the order of the squares. -/
theorem pl_squares (g : uc_base Q e o G) (d : sc_pair Q D D) (h : sc_pair Q H H)
    (test : ∀ A, sc_pair Q A A →
      let T := ir_push D A
      let J := fun x y => ∃ z, A z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) :
    rs_natural Q (Chain D D) (Chain H H) := by
  have s := sc_join d d
  have r := sc_join h h
  have b : Bridge Q Q D := ⟨d.1.1,d.1.2.1,fun u v => d.2.2 u v⟩
  rcases pl_cases g d h (test _ h) with ord|rev
  · intro x y u v t xu xy yt uv
    exact rs_compose ⟨s.1.1,s.1.2.1,fun u v => s.2.2 u v⟩ h ord ord xu xy yt uv
  rcases pl_cases g d r (test _ r) with ord|rev'
  · intro x y u v t xu xy yt uv
    exact ord xu xy yt uv
  have tr := ir_pair b r
  have twice : rs_natural Q (ir_push D (Chain H H)) H := by
    intro x y u v t xu xy yt uv
    exact pl_doubled d (pl_alternate h (ir_pair b h) rev) xu xy yt uv
  have square : rs_natural Q (ir_push D (Chain H H)) (Chain H H) := by
    intro x y u v t xu xy yt uv
    exact rs_compose ⟨tr.1.1,tr.1.2.1,fun u v => tr.2.2 u v⟩ h twice twice xu xy yt uv
  intro x y u v t xu xy yt uv k
  exact (uc_central g r (pl_tie r tr square rev') s xy xu uv yt k).symm

/-- No direction is specified for the transported comparison.
Even independent choices of direction on the two passes suffice. -/
theorem pl_return (p : cf_frame Q e o M) :
    (∀ D H, sc_pair Q D D → sc_pair Q H H →
      let T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b
      let J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ↔
    (∀ D H, sc_pair Q D D → sc_pair Q H H → co_overlap Q D H) := by
  constructor
  · intro test
    obtain ⟨sym,A,N,a,g⟩ := cf_marked.mp ⟨M,p⟩
    obtain ⟨_,_,_,_,_,trial⟩ := g.2.2.2.2
    obtain ⟨_,_,_,_,ek,_⟩ := co_ref trial (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
    apply (uc_before sym a g).mpr
    apply sq_units g
    intro D H d h
    have s := sc_join d d
    refine co_of_natural ⟨s.1.1,s.1.2.1,fun u v => s.2.2 u v⟩ (sc_join h h) ?_ ek
    apply pl_squares g d h
    intro B b
    obtain ⟨x,y,z,t,xy,yz,xt,zt⟩ := test D B
      ((uc_same_actions sym a g).mpr d) ((uc_same_actions sym a g).mpr b)
    obtain ⟨u,ut⟩ := a.1.2.1 t
    exact ⟨x,y,z,u,xy,yz,⟨t,ut,xt⟩,⟨t,ut,zt⟩⟩
  intro test D H d h
  obtain ⟨x,y,z,t,⟨a,⟨i,ai,ix⟩,j,aj,jy⟩,⟨b,⟨k,bk,ky⟩,l,bl,lz⟩,xt,zt⟩ :=
    (sq_return p).mpr test D H d h
  exact ⟨x,y,z,t,⟨i,ix,.inl ⟨a,j,ai,jy,aj⟩⟩,⟨k,ky,.inl ⟨b,l,bk,lz,bl⟩⟩,xt,zt⟩

end

/-! ## ReturnReadingCriterion -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o a b h x y z t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J T : X → X → Prop}

/-- The returned comparison in the product test may be followed
in either direction, independently on both passes. -/
def rdr_datum (Q : X → X → Prop) :=
  (∀ D H, sc_pair Q D D → sc_pair Q H H →
      let T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b
      let J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧
  ∃ e o M, rdr_base Q e o M ∧ rg_recur Q M

theorem rdr_products (h : oc_frame Q e o M) :
    (∀ D H, sc_pair Q D D → sc_pair Q H H →
      let T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b
      let J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ↔
    (∀ D H, sc_pair Q D D → sc_pair Q H H →
    let J := fun x y => ∃ z, Chain D H z x ∧ Chain H D z y
    ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) :=
  (pl_return (oc_forward h)).trans (oc_products h).symm

theorem rdr_exact : rdr_datum Q ↔ oc_datum Q := by
  constructor
  · rintro ⟨test,e,o,M,h⟩
    have prev := rdr_marked.mp h
    exact ⟨(rdr_products prev).mp test,e,o,M,prev⟩
  rintro ⟨test,e,o,M,h⟩
  exact ⟨(rdr_products h).mpr test,e,o,M,rdr_marked.mpr h⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeCompleteFrame -/
section
open NativeIncidencePlane (Radial Grid Times)
open AreaLaw
open PencilMoves (zero_axis)
open PencilMoves (product_axis)
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f k x y o a b r s t u v l m n : X}
variable {K : X → X → X → Prop}
variable {D : X → X → Prop}

def TurnSecond (Q : X → X → Prop) (e f b x u : X) :=
  ∃ l t r, Grid Q e f l t x ∧ Times Q e f t b r ∧ Grid Q e f l r u

theorem turn_second (p : Spine Q e f o) (adj : Adjoint Q e f b k)
    (unit : Times Q e f b k e) : ProbeSymmetry Q (TurnSecond Q e f b) := by
  have rb := (product_axes unit).1
  have live := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr unit) p.unit).1
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨_,_,gx⟩ := p.cover x
    obtain ⟨_,m⟩ := p.product gx.2.1 rb
    obtain ⟨_,gu⟩ := p.incidence.make p.moves gx.1 (product_axis m)
    exact ⟨_,_,_,_,gx,m,gu⟩
  · intro u
    obtain ⟨_,_,gu⟩ := p.cover u
    obtain ⟨_,rt,m,_⟩ := p.divide_right rb live gu.2.1
    obtain ⟨_,gx⟩ := p.incidence.make p.moves gu.1 rt
    exact ⟨_,_,_,_,gx,m,gu⟩
  rintro x y u v ⟨_,_,_,gx,xb,gu⟩ ⟨_,_,_,gy,yb,gv⟩
  obtain ⟨_,s⟩ := adjoint_exists p gy.1
  obtain ⟨_,t⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,m⟩ := p.product gx.1 s.1
  obtain ⟨_,n⟩ := p.product gx.2.1 t.1
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (product_axis m) (product_axis n)
  obtain ⟨_,kt⟩ := p.product adj.1 t.1
  have undo := p.associate xb unit (p.unit_right gx.2.1)
  have lhs := pair_grid p gx gy s t m n sum
  have rhs := pair_grid p gu gv s (t.product p adj yb kt) m (mul_chain p undo kt n) sum
  exact (probe_equal p lhs rhs).mpr rfl

theorem second_action (p : Spine Q e f o) (a : Anchor Q e)
    (k : PreservesProbes Q K) (v : Normal Q y) (r : Same Q e o y) :
    ∃ D, Transport K D ∧ D e e ∧ D f y := by
  obtain ⟨u,b,gy⟩ := p.cover y
  have hu := p.silent gy.1 (link r (flip gy.2.2.1))
  subst u
  obtain ⟨_,adj⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,bb⟩ := p.product gy.2.1 adj.1
  have ops := Seed.moves p.incidence p.moves
  have yy := pair_grid p gy gy (adjoint_zero p) adj (p.times_zero_left (zero_axis p.origin))
    bb (ops.commute p.origin (ops.plus_zero (product_axis bb) p.origin))
  have unit := pair_unique p yy (normal_pair p a v)
  have act := turn_second p adj (unit ▸ bb)
  have ge := p.row_zero (show Radial Q e e from .inl rfl)
  exact ⟨_,⟨act.1,act.2.1,fun l m => k _ _ _ _ (act.2.2 l m)⟩,
    ⟨_,_,_,ge,p.times_zero_left gy.2.1,ge⟩,⟨_,_,_,p.incidence.mark p.origin,p.unit_left gy.2.1,gy⟩⟩

end

/-! ## NativeTriangleRight -/
section
open NativeIncidencePlane (Grid Times)
open AreaLaw
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y o a b r s m : X}

def RightScale (Q : X → X → Prop) (e f i x y : X) :=
  ∃ a b r s, Grid Q e f a b x ∧ Times Q e f a i r ∧ Times Q e f b i s ∧ Grid Q e f r s y

theorem RightScale.axis (p : Spine Q e f o) (m : Times Q e f x i y) :
    RightScale Q e f i x y :=
  ⟨x,o,y,o,p.row_zero (product_axes m).1,m,p.times_zero_left (product_axes m).2,
    p.row_zero (product_axis m)⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## ReturnProjectivityRight -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Origin Radial)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d k x y u v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {s g : X}

theorem pj_right_covers (p : Spine Q e f o) (ra : Radial Q e a) (na : ¬ Origin Q a) :
    Covers (RightScale Q e f a) := by
  constructor
  · intro x
    obtain ⟨_,_,g⟩ := p.cover x
    obtain ⟨_,ai⟩ := p.product g.1 ra
    obtain ⟨_,bi⟩ := p.product g.2.1 ra
    obtain ⟨_,k⟩ := p.incidence.make p.moves (product_axis ai) (product_axis bi)
    exact ⟨_,_,_,_,_,g,ai,bi,k⟩
  · intro y
    obtain ⟨_,_,k⟩ := p.cover y
    obtain ⟨_,r,ai,_⟩ := p.divide_right ra na k.1
    obtain ⟨_,s,bi,_⟩ := p.divide_right ra na k.2.1
    obtain ⟨_,g⟩ := p.incidence.make p.moves r s
    exact ⟨_,_,_,_,_,g,ai,bi,k⟩

/-- On the first leg multiply each coordinate on the right by a.
    On the other leg use the adjoint of its inverse. Adjoint reverses the
    order so that the inverse factors are adjacent in each pairing term. -/
theorem pj_right_pair (p : Spine Q e f o) (ra : Radial Q e a) (na : ¬ Origin Q a) :
    ∃ b, pj_pair Q (RightScale Q e f a) (RightScale Q e f b) := by
  obtain ⟨d,rd,nd,ad,_,_⟩ := p.two_sided_inverse ra na
  obtain ⟨b,db⟩ := adjoint_exists p rd
  have bd := db.reverse p
  refine ⟨b,pj_right_covers p ra na,pj_right_covers p db.1 (db.live p nd),?_⟩
  rintro x y u v ⟨_,_,_,_,gx,ia,ja,gu⟩ ⟨_,_,_,_,gy,mb,nb,gv⟩
  obtain ⟨_,ms⟩ := adjoint_exists p gy.1
  obtain ⟨_,ns⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,dm⟩ := p.product rd ms.1
  obtain ⟨_,dn⟩ := p.product rd ns.1
  obtain ⟨_,im⟩ := p.product gx.1 ms.1
  obtain ⟨_,jn⟩ := p.product gx.2.1 ns.1
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis im) (product_axis jn)
  have left := pair_grid p gx gy ms ns im jn sum
  have right := pair_grid p gu gv (ms.product p bd mb dm) (ns.product p bd nb dn)
    (p.associate ia (p.inverse_undo ad dm) im) (p.associate ja (p.inverse_undo ad dn) jn) sum
  exact (probe_equal p left right).mpr rfl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeTriangleUnit -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f x y o a u v : X}

theorem normal_mixed (p : Spine Q e f o)
    (normal : ∀ {u v}, Adjoint Q e f u v → CommutesAt Q e f u v) :
    MixedCommute Q e f o := by
  intro a x y ha ax zero
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,u⟩ := ops.sum_exists p.origin ha.radial ax.radial
  obtain ⟨_,v⟩ := ops.sum_exists p.origin ha.radial ax.1
  obtain ⟨_,double⟩ := ops.sum_exists p.origin ha.radial ha.radial
  have trace := p.plus_medial u v double zero (ops.plus_zero double.1 p.origin)
  obtain ⟨_,uu⟩ := p.product u.1 u.1
  have total := skew_sum p trace ⟨_,uu,uu⟩ (normal (ha.add p ax u v))
  obtain ⟨_,ua,au⟩ := skew_halve p u.1 double total
  obtain ⟨_,aa⟩ := p.product ha.radial ha.radial
  exact commute_remainder p u ⟨_,aa,aa⟩ ⟨_,au,ua⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw

/-! ## ReturnPhaseLabCycle -/
section
open NativeIncidencePlane (Origin Radial Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c h i j x y z u t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign

/-- Cyclic invariance for one phase, x (i x*) = (i x*) x.
The only free scalar in the test is x. -/
def phl_cycle (Q : X → X → Prop) (e f i : X) :=
  ∀ {x y u}, Adjoint Q e f x y → Times Q e f i y u → CommutesAt Q e f x u

/-- Apply the same test at 1 + x, remove 1, and subtract the
reading at x. This proves centrality before any normality assumption. -/
theorem phl_centre (p : Spine Q e f o) (cy : phl_cycle Q e f i) :
    ScalarCentre Q e f i := by
  intro x z ix
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨ri,rx⟩ := product_axes ix
  obtain ⟨y,xy⟩ := adjoint_exists p rx
  obtain ⟨_,ex⟩ := ops.sum_exists p.origin (show Radial Q e e from .inl rfl) rx
  obtain ⟨_,ey⟩ := ops.sum_exists p.origin (show Radial Q e e from .inl rfl) xy.1
  obtain ⟨_,iy⟩ := p.product ri xy.1
  obtain ⟨_,iu⟩ := p.product ri ey.1
  have r := product_axis iu
  obtain ⟨_,ab,ba⟩ := cy ((adjoint_unit p).add p xy ex ey) iu
  obtain ⟨_,ux,xu⟩ := commute_remainder p ex
    ⟨_,p.unit_right r,p.unit_left r⟩ ⟨_,ba,ab⟩
  have sum := p.left_dist ey (p.unit_right ri) iy iu
  obtain ⟨_,xi,ix'⟩ := commute_remainder p (ops.commute p.origin sum)
    (cy xy iy) ⟨_,xu,ux⟩
  exact p.incidence.rays.single ix' ix ▸ xi

/-- The nonzero phase now cancels from the cyclic identity. -/
theorem phl_normal (p : Spine Q e f o) (ri : Radial Q e i)
    (live : ¬ Origin Q i) (cy : phl_cycle Q e f i)
    (xy : Adjoint Q e f x y) : CommutesAt Q e f x y := by
  obtain ⟨_,iy⟩ := p.product ri xy.1
  exact commute_factor p live iy (ScalarCentre.at_point p
    (fun t => phl_centre p cy t) ri xy.radial) (cy xy iy)

/-- Any nonreal scalar works, with no prescribed square or norm. -/
theorem phl_iff (p : Spine Q e f o) (ij : Adjoint Q e f i j) (ne : i ≠ j) :
    phl_cycle Q e f i ↔ Abelian Q e f := by
  constructor
  · intro cy
    have live : ¬ Origin Q i := by
      intro h
      obtain rfl := p.pin h
      exact ne (adjoint_unique p (adjoint_zero p) ij)
    have mix : MixedCommute Q e f o := fun a b c =>
      normal_mixed p (fun xy => phl_normal p ij.radial live cy xy) a b c
    exact fun {_ _ _} t => centre_abelian p (mixed_norms p mix) ij ne (fun u => phl_centre p cy u) t
  intro ab x y u xy iy
  obtain ⟨_,xu⟩ := p.product xy.radial (product_axis iy)
  exact ⟨_,xu,ab xu⟩

end

/-! ## ReturnPhaseLabRead -/
section
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h i j k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {A B G J P T V : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

theorem phl_contact (g : uc_process Q e o G) (h : sc_pair Q P J) :
    phl_read Q e P := by
  intro A B m
  have t := sc_join (rb_shift_back (sc_swap g.1.1 m)) h
  obtain ⟨u,eu⟩ := (sc_join t m).1.1 e
  obtain ⟨v,ev⟩ := (sc_join m t).1.1 e
  exact ⟨u,v,eu,ev,uc_pairs g m t eu ev⟩

/-- An existential agreement at e gives a definite scalar identity
even if the two paths chose different names. -/
theorem phl_paths (d : Bridge Q R F) (de : F e E)
    (sep : ∀ a b, SameRow R a b → a=b) (p : Spine R E I O)
    (m : sc_pair Q A B) (s : sc_pair Q T V)
    {r t : Y} (dx : F x r) (dy : F y t) (ex : A e x) (ey : T e y)
    (ans : ∃ u v, Chain T A e u ∧ Chain A T e v ∧ SameRow Q u v) :
    CommutesAt R E I r t := by
  obtain ⟨u,v,⟨b,eb,bu⟩,⟨a,ea,av⟩,row⟩ := ans
  obtain ⟨l,dl⟩ := d.left a
  obtain ⟨k,dk⟩ := d.left b
  obtain ⟨w,dw⟩ := d.left u
  obtain ⟨z,dz⟩ := d.left v
  have hl := sep _ _ ((ir_push_row d dx dl).mp (sc_row m ex ea))
  subst r
  have hk := sep _ _ ((ir_push_row d dy dk).mp (sc_row s ey eb))
  subst t
  have hw := sep _ _ ((ir_push_row d dw dz).mp row)
  subst z
  have mx : ir_push F A E l := ⟨_,_,de,dl,ea⟩
  have sy : ir_push F T E k := ⟨_,_,de,dk,eb⟩
  have r1 := (p.aligned_axis _).mp ((ir_pair d m).1.aligned mx)
  have r2 := (p.aligned_axis _).mp ((ir_pair d s).1.aligned sy)
  exact ⟨_,sc_product p (ir_pair d m) mx r2 ⟨_,_,dk,dw,bu⟩,
    sc_product p (ir_pair d s) sy r1 ⟨_,_,dl,dz,av⟩⟩

/-- The reversed mate reads the adjoint. Pull each nonzero scalar back
to one motion, with the zero case handled by absorption. -/
theorem phl_scalar (g : uc_base Q e o G) (d : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a b, SameRow R a b → a=b)
    (p : Spine R E I O) (anc : Anchor R E) (h : sc_pair Q P J)
    {r : Y} (di : F i r) (ei : P e i) (test : phl_read Q e P) :
    phl_cycle R E I r := by
  intro x y u xy iy
  obtain ⟨a,da,_,ra⟩ := d.flip.ray de xy.radial
  rcases ct_partner (uc_initial g) ra with rfl|⟨A,B,m,ea⟩
  · obtain rfl := sep _ _ (d.same_row da dz)
    exact ⟨_,p.times_zero_left (product_axis iy),p.times_zero_right (product_axis iy)⟩
  obtain ⟨b,be⟩ := m.2.1.2.1 e
  obtain ⟨k,dk⟩ := d.left b
  obtain ⟨c,bc⟩ := h.1.1 b
  obtain ⟨l,dl⟩ := d.left c
  have ex : ir_push F A E x := ⟨_,_,de,da,ea⟩
  have ye : ir_push F B k E := ⟨_,_,dk,de,be⟩
  obtain rfl := adjoint_unique p xy (rs_adjoint p anc (ir_pair d m) ex ye)
  have er : ir_push F P E r := ⟨_,_,de,di,ei⟩
  obtain rfl := p.incidence.rays.single iy
    (sc_product p (ir_pair d h) er xy.1 ⟨_,_,dk,dl,bc⟩)
  exact phl_paths d de sep p m (sc_join (rb_shift_back (sc_swap g.1 m)) h)
    da dl ea ⟨b,be,bc⟩ (test A B m)

/-- Any one paired motion whose forward and reversed partner readings
differ suffices. Neither centrality nor a quarter-turn is assumed. -/
theorem phl_raw (g : uc_base Q e o G) (h : sc_pair Q P J)
    (ei : P e i) (je : J j e) (ne : ¬ SameRow Q i j) :
    uc_process Q e o G ↔ phl_read Q e P := by
  refine ⟨fun u => phl_contact u h,?_⟩
  intro test
  obtain ⟨Y,R,F,E,I,O,d,sep,_,de,dz,p,anc⟩ := uc_plane g
  obtain ⟨r,di⟩ := d.left i
  obtain ⟨s,dj⟩ := d.left j
  have ij : Adjoint R E I r s := rs_adjoint p anc (ir_pair d h)
    ⟨_,_,de,di,ei⟩ ⟨_,_,dj,de,je⟩
  have rs : r ≠ s := by
    intro eq
    subst s
    exact ne ((ir_push_row d di dj).mpr (fun _ => Iff.rfl))
  refine uc_edges.mpr ⟨g,(uc_chart_iff g d de dz sep p anc).mpr ?_⟩
  exact fun t => (phl_iff p ij rs).mp
    (phl_scalar g d de dz sep p anc h di ei test) t

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeUnitRegions -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f o : X}
variable (p : Spine Q e f o)
include p

theorem unit_square : SquareValue Q e f e := ⟨_,_,adjoint_unit p,p.unit_left (.inl rfl)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw

/-! ## ReturnPhaseLabChart -/
section
open NativeIncidencePlane (Plus Times)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a h i j : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign

/-- A root of minus one is nonreal already on the pre-test chart.
Otherwise it would represent minus one as a squared norm. -/
theorem phl_nonreal (p : Spine Q e f o) (neg : Plus Q e f e a o)
    (sq : Times Q e f i i a) (ij : Adjoint Q e f i j) : i ≠ j := by
  intro h
  subst j
  exact norm_sum_live p (unit_square p) ⟨_,_,ij,sq⟩ p.unit neg p.origin

end

/-! ## ReturnPhaseLabPair -/
section
open NativeIncidencePlane (Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h i j k m x y u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {A B G H J P V : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Before the test, the base supplies a motion with distinct
forward and reverse-mate images of e. -/
theorem phl_witness (g : uc_base Q e o G) :
    ∃ P J i j, sc_pair Q P J ∧ P e i ∧ J j e ∧ ¬ SameRow Q i j := by
  obtain ⟨Y,R,F,E,I,O,d,sep,_,de,dz,p,anc⟩ := uc_plane g
  obtain ⟨n,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin
    (show Radial R E E from .inl rfl) (zero_axis p.origin)
  obtain ⟨r,sq⟩ := uc_roots g d de dz sep p
    ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  obtain ⟨i,di,_,ri⟩ := d.flip.ray de (product_axes sq).1
  rcases ct_partner (uc_initial g) ri with rfl|⟨P,J,h,ei⟩
  · obtain rfl := sep _ _ (d.same_row di dz)
    exact (phl_nonreal p neg sq (adjoint_zero p) rfl).elim
  obtain ⟨j,je⟩ := h.2.1.2.1 e
  obtain ⟨s,dj⟩ := d.left j
  have ij : Adjoint R E I r s := rs_adjoint p anc (ir_pair d h)
    ⟨_,_,de,di,ei⟩ ⟨_,_,dj,de,je⟩
  exact ⟨P,J,i,j,h,ei,je,fun row =>
    phl_nonreal p neg sq ij (sep _ _ ((ir_push_row d di dj).mp row))⟩

/-- The polarity change preserves every paired action. The centrality
of the switching sign is supplied by the pre-test base. -/
theorem phl_pair (sym : ∀ x y, Q x y → Q y x)
    (d : sc_pair Q D D) (g : uc_base (ProbeHit Q D) e o G) :
    sc_pair Q H J ↔ sc_pair (ProbeHit Q D) H J := by
  have col {a b : X} (row : SameRow (ProbeHit Q D) a b) (u : X) : Q u a ↔ Q u b := by
    have r := (lm_twist_row sym d).mp row
    exact ⟨fun h => sym _ _ ((r u).mp (sym _ _ h)),fun h => sym _ _ ((r u).mpr (sym _ _ h))⟩
  have key {V : X → X → Prop} (m : sc_pair (ProbeHit Q D) J V) :
      rs_natural (ProbeHit Q D) D J :=
    fun a b c k => uc_central g (uc_column sym d)
      (fun _ _ _ xy yz => uc_twice sym d g.1 xy yz) m a b c k
  constructor
  · intro h
    have t := sc_swap sym h
    have s := sc_join (sc_join d t) (rb_shift_back d)
    have a : sc_pair (ProbeHit Q D) J (Chain (Chain D H) (Reverse D)) := by
      refine ⟨(uc_column_line sym d).mp t.1,(uc_column_line sym d).mp s.2.1,?_⟩
      rintro x y u v xu ⟨j,⟨i,yi,ij⟩,vj⟩
      exact (rb_hit sym d yi x).trans ((t.2.2 xu ij).trans (rb_hit sym d vj u).symm)
    refine ⟨(uc_column_line sym d).mp h.1,a.1,?_⟩
    intro x y u v xu yv
    obtain ⟨i,yi⟩ := d.1.1 y
    obtain ⟨j,vj⟩ := d.1.1 v
    obtain ⟨k,ik⟩ := h.2.1.1 i
    exact (rb_hit sym d yi x).trans ((h.2.2 xu ik).trans
      ((col (key a yi yv vj ik) u).symm.trans (rb_hit sym d vj u).symm))
  intro h
  refine ⟨(uc_column_line sym d).mpr h.1,(uc_column_line sym d).mpr h.2.1,?_⟩
  intro x y u v xu yv
  obtain ⟨i,iy⟩ := d.1.2.1 y
  obtain ⟨j,ij⟩ := h.2.1.1 i
  obtain ⟨k,jk⟩ := d.1.1 j
  exact (rb_hit sym d iy x).symm.trans ((h.2.2 xu ij).trans
    ((rb_hit sym d jk u).trans (col (key (sc_swap g.1 h) iy ij jk yv) u)))

theorem phl_preserved (sym : ∀ x y, Q x y → Q y x)
    (d : sc_pair Q D D) (g : uc_base (ProbeHit Q D) e o G) :
    phl_read Q e P ↔ phl_read (ProbeHit Q D) e P := by
  constructor
  · intro h A B m
    obtain ⟨u,v,a,b,row⟩ := h A B ((phl_pair sym d g).mpr m)
    exact ⟨u,v,a,b,(lm_twist_row sym d).mpr row⟩
  intro h A B m
  obtain ⟨u,v,a,b,row⟩ := h A B ((phl_pair sym d g).mp m)
  exact ⟨u,v,a,b,(lm_twist_row sym d).mp row⟩

end

/-! ## ReturnPhaseLabDatum -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o d h i j k t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {J P : X → X → Prop}

/-- Every recurring base already admits such a pair. No phase,
field, polarity, antipode or centrality is supplied. -/
theorem phl_motion (h : rdr_base Q e o M ∧ rg_recur Q M) :
    ∃ P J i j, sc_pair Q P J ∧ P e i ∧ J j e ∧ ¬ SameRow Q i j := by
  obtain ⟨sym,D,N,d,g⟩ := cf_marked.mp ⟨M,oc_forward (rdr_marked.mp h)⟩
  obtain ⟨P,J,i,j,t,ei,je,ne⟩ := phl_witness g
  exact ⟨P,J,i,j,(phl_pair sym d g).mpr t,ei,je,
    fun row => ne ((lm_twist_row sym d).mpr row)⟩

/-- Fix any such motion on the original incidence. The test only uses
the motion, its input mark, and the original incidence. -/
theorem phl_marked (h : rdr_base Q e o M ∧ rg_recur Q M)
    (t : sc_pair Q P J) (ei : P e i) (je : J j e) (ne : ¬ SameRow Q i j) :
    rdr_datum Q ↔ phl_read Q e P := by
  have frame := rdr_marked.mp h
  obtain ⟨sym,D,N,d,g⟩ := cf_marked.mp ⟨M,oc_forward frame⟩
  have link := (rdr_products frame).trans ((oc_products frame).trans
    ((uc_before sym d g).trans ((phl_raw g ((phl_pair sym d g).mp t) ei je
      (fun row => ne ((lm_twist_row sym d).mp row))).trans (phl_preserved sym d g).symm)))
  exact ⟨fun k => link.mp k.1,fun r => ⟨link.mpr r,e,o,M,h⟩⟩

end

/-! ## ReturnContactCycle -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A B J P T : X → X → Prop}

/-- Every forward pair reflects incidence, and e has a positive reading. -/
theorem cpx_pairs (h : cpx_base Q e o M) :
    (∀ A B, pmv_pair Q A B → sc_pair Q A B) ∧ ∃ t, Q e t := by
  obtain ⟨sym,step,f,D,q,d,r,_⟩ := h
  have out := ge_off sym (pmv_live d (ex_live_e sym step)) q
  obtain ⟨b,be⟩ := (ex_contact_of sym step q).1
  exact ⟨fun _ _ => pmv_reflect sym (pmv_axis r) out,b,sym _ _ be⟩

/-- A pair witnessing distinct readings is produced by the base before
the cyclic test. The same positive column distinguishes the two outputs. -/
theorem cpx_witness (h : cpx_base Q e o M) (r : rg_recur Q M) :
    ∃ P J i j t, pmv_pair Q P J ∧ P e i ∧ J j e ∧ Q i t ∧ ¬ Q j t := by
  obtain ⟨P,J,i,j,p,ei,je,ne⟩ := phl_motion ⟨cpx_read h,r⟩
  obtain ⟨a,ea⟩ := (cpx_pairs h).2
  obtain ⟨t,at'⟩ := p.2.1.1 a
  have it := (p.2.2 ei at').mp ea
  have ji := (p.1.2.2 ei j).mp (p.2.1.aligned je)
  exact ⟨P,J,i,j,t,pmv_of p,ei,je,it,fun jt =>
    ne (ge_touch (total_aligned_flip ji) it jt)⟩

/-- Checking one common positive column at the two endpoints is enough.
The endpoints already lie on the same direction. -/
theorem cpx_compare (h : cpx_base Q e o M) (p : pmv_pair Q P J) :
    phl_read Q e P ↔ (∀ A B, pmv_pair Q A B →
      let T := fun x y => ∃ z, B z x ∧ P z y
      ∃ u v t, Chain T A e u ∧ Chain A T e v ∧ Q u t ∧ Q v t) := by
  obtain ⟨upgrade,t,et⟩ := cpx_pairs h
  have prep {A B} (m : sc_pair Q A B) :=
    sc_join (rb_shift_back (sc_swap h.1 m)) (upgrade P J p)
  constructor
  · intro test A B m
    have w := upgrade A B m
    obtain ⟨u,v,a,b,row⟩ := test A B w
    have s := sc_join (prep w) w
    obtain ⟨i,ti⟩ := s.2.1.1 t
    have ui := (s.2.2 a ti).mp et
    exact ⟨u,v,i,a,b,ui,(row i).mp ui⟩
  intro test A B m
  obtain ⟨u,v,k,a,b,uk,vk⟩ := test A B (pmv_of m)
  have eu := sc_join (prep m) m
  have ev := sc_join m (prep m)
  have uv := (ev.1.2.2 b u).mp (total_aligned_flip (eu.1.aligned a))
  exact ⟨u,v,a,b,ge_touch uv uk vk⟩

/-- For any available distinguishing pair, the single cyclic test is
equivalent to the full product condition at the given base. -/
theorem cpx_cycle (h : cpx_base Q e o M) (r : rg_recur Q M)
    (p : pmv_pair Q P J) (ei : P e i) (je : J j e) (it : Q i t) (jt : ¬ Q j t) :
    rdr_datum Q ↔ (∀ A B, pmv_pair Q A B →
      let T := fun x y => ∃ z, B z x ∧ P z y
      ∃ u v t, Chain T A e u ∧ Chain A T e v ∧ Q u t ∧ Q v t) :=
  (phl_marked ⟨cpx_read h,r⟩ ((cpx_pairs h).1 P J p) ei je
    (fun row => jt ((row t).mp it))).trans (cpx_compare h p)

end

/-! ## ReturnContactDatum -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o h i j x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}
variable {A B J P T : X → X → Prop}

/-- A marked displacement, forward turns on the contacts of e,
and one distinguishing pair whose two product orders have a common
positive comparison. The same pair is used in every test. -/
def cpx_datum (Q : X → X → Prop) :=
  ∃ e o M, cpx_base Q e o M ∧ rg_recur Q M ∧
    ∃ P J i j t, pmv_pair Q P J ∧ P e i ∧ J j e ∧ Q i t ∧ ¬ Q j t ∧
    ∀ A B, pmv_pair Q A B →
      let T := fun x y => ∃ z, B z x ∧ P z y
      ∃ u v t, Chain T A e u ∧ Chain A T e v ∧ Q u t ∧ Q v t

theorem cpx_exact : cpx_datum Q ↔ rdr_datum Q := by
  constructor
  · rintro ⟨e,o,M,h,r,P,J,i,j,t,p,ei,je,it,jt,test⟩
    exact (cpx_cycle h r p ei je it jt).mpr test
  intro s
  obtain ⟨e,o,M,v,r⟩ := s.2
  have h := cpx_restore v
  obtain ⟨P,J,i,j,t,p,ei,je,it,jt⟩ := cpx_witness h r
  exact ⟨e,o,M,h,r,P,J,i,j,t,p,ei,je,it,jt,(cpx_cycle h r p ei je it jt).mp s⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
