import ThermalThree

/-! A loss of contact information after one replacement, on the entire input plane. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d i j m p s t u v x y z : X}

/-- On a matched sphere with squared radius m = s/(1+s) and s > 1,
    every pairing in the first disk lies strictly inside the pairing bound.
    Compare 4a ≤ 1 with (2m)² > 1 by doubling twice. -/
theorem trace_one_window (w : rw_marked Q e o f M D P)
    (high : ro_less Q e o e s) (mt : IntrinsicSum Q m t e)
    (pt : ro_positive Q e o t) (ts : am_mul Q e o t s m)
    (aa : IntrinsicSum Q a a b) (bb : IntrinsicSum Q b b c)
    (ce : RadialLe Q e o c e) :
    ∃ r, am_mul Q e o m m r ∧ ro_less Q e o a r := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨q,pq,eq⟩ := high
  have pm := ro_times w pt (ro_rise w (ro_unit w).1 pq eq) ts
  have rm := am_star_axis w (ro_self w pm.1)
  have tm := (ro_dilate w pt (am_one_right w (ad_axis w ts)) ts).mp ⟨q,pq,eq⟩
  obtain ⟨h,mh⟩ := add m m
  have eh := (thermal_translate w mt mh).mp tm
  have ph := ro_rise w pm.1 pm mh
  have rh := am_star_axis w (ro_self w ph.1)
  obtain ⟨r,mm,_⟩ := am_total w rm m
  obtain ⟨j,hm,_⟩ := am_total w rh m
  obtain ⟨k,hh,_⟩ := am_total w rh h
  have rr := ad_right w g mh mm mm hm
  have jj := ag_distrib w mh hm hm hh
  have ek := ro_trans w eh ((ro_dilate w ph (am_one_right w rh) hh).mp eh)
  obtain ⟨i,two⟩ := add e e
  have pi := ro_rise w (ro_unit w).1 (ro_unit w) two
  have scale {a b} (h : IntrinsicSum Q a a b) := (ri_double w two).mpr h
  have bj := (ro_dilate w pi (scale bb) (scale jj)).mpr (thermal_le_lt w ce ek)
  exact ⟨r,mm,(ro_dilate w pi (scale aa) (scale rr)).mpr bj⟩

/-- Every input of squared radius at least one forces every first-stage
    label by itself. At equality, reuse the matched sphere directly.
    Above equality, realize each first-disk pairing on the larger sphere. -/
theorem trace_one_saturates (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xx : ap_value Q e o x x s) (le : RadialLe Q e o e s) :
    let F := PairedOutputs Q e o K L
    let H := F (SameRow Q e)
    ∀ y z, thermal_rebuild_trace F H x y z ↔ H z := by
  intro F H y z
  refine ⟨fun hit => hit.1,?_⟩
  intro hz
  refine ⟨hz,?_⟩
  intro U ux _
  obtain ⟨d,nd,ed⟩ := le
  rcases ro_cases w d with zero|live
  · have es := (rc_add_zero w zero).mp ed
    have move : ∀ {a b i}, SameRow Q e a → SameRow Q e b → K a b i → K x x i := by
      intro a b i ea eb hit
      obtain ⟨r,abr,out⟩ := (kc _ _ _).mp hit
      have er := ap_unique w (ap_compat w (ap_scalar w am_unit) ea eb am_refl) abr
      exact (kc _ _ _).mpr ⟨r,ap_compat w xx am_refl am_refl (am_trans (am_rev es) er),out⟩
    have send : ∀ {v}, MatchedRows Q e o K L (SameRow Q e) v →
        MatchedRows Q e o K L U v := by
      rintro v ⟨ball,a,i,ea,ai,vi⟩
      exact ⟨ball,x,i,ux,move ea ea ai,vi⟩
    rcases hz with ⟨a,b,ea,eb,hit⟩|⟨u,v,mu,mv,hit⟩
    · exact .inl ⟨x,x,ux,ux,move ea eb hit⟩
    exact .inr ⟨u,v,send mu,send mv,hit⟩
  obtain ⟨B,p,a,b,c,i,rB,bp,pp,aa,bb,ce,Bi,iz⟩ := thermal_first_disk w kc lp hz
  obtain ⟨u,m,t,uu,mt,pt,ts,sphere⟩ := thermal_pair_sphere w kc lp ux xx
  obtain ⟨r,mm,lt⟩ := trace_one_window w ⟨d,⟨nd,live⟩,ed⟩ mt pt ts aa bb ce
  have attain : ∃ v, ap_value Q e o v v m ∧ ap_value Q e o u v p := by
    rcases ro_cases w a with zero|nz
    · obtain ⟨q,pq,aq⟩ := lt
      have pr := ro_rise w (ro_diag w pp) pq aq
      have nm := fun mo => pr.2 ((am_zero w mm).mpr (.inl mo))
      obtain ⟨v,⟨_,_,vv,uv⟩,_⟩ := frame_complete w uu nm
      exact ⟨v,vv,ap_compat w uv am_refl am_refl (am_rev ((ah_anisotropic w pp).mp zero))⟩
    exact thermal_pair_interpolate w ee uu pp nz (az_diff_axis w rB am_unit bp) lt mm
  obtain ⟨v,vv,uv⟩ := attain
  obtain ⟨q,pq⟩ := (an_group w).reversible.onto p o
  obtain ⟨j,Bj,Bi⟩ := Bi
  exact .inr ⟨u,v,sphere u uu,sphere v vv,
    (lp _ _ _).mpr ⟨p,q,i,uv,pq,⟨B,j,ro_back w bp pq,Bj,Bi⟩,.inr iz⟩⟩

/-- Use a perpendicular unit v. The rows v + e and v − e have squared
    radius two and contact v. Only the first contacts e. No scalar
    contacts v, so neither row can be a label of either table. -/
theorem trace_one_offsets (w : rw_marked Q e o f M D P) (ee : Q e e) :
    ∃ i x y, IntrinsicSum Q e e i ∧ ap_value Q e o x x i ∧ ap_value Q e o y y i ∧
      Q x e ∧ ¬ Q y e ∧ ∀ z, Aligned Q e z → ¬ SameRow Q z x ∧ ¬ SameRow Q z y := by
  have unit := ap_scalar w am_unit
  obtain ⟨v,vv,ve⟩ := thermal_normal w e
  have frame : PlaneFrame Q e o e v e := ⟨am_one_live w,vv,unit,ve⟩
  obtain ⟨i,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨n,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨x,a,vx,xx,xa,ea⟩ := thermal_frame_offset w ee frame (ro_unit w)
    am_one_left am_star_one am_one_left am_one_left two
  obtain ⟨y,b,vy,yy,yb,eb⟩ := thermal_frame_offset w ee frame (ro_unit w)
    am_one_left (an_self w neg) (sign_unit w neg) am_one_left two
  have xe := ap_compat w xa am_refl am_refl (am_congr w ea am_one_left am_refl am_refl)
  have yn := ap_compat w yb am_refl am_refl (am_congr w eb am_one_left am_refl am_refl)
  refine ⟨i,x,y,two,xx,yy,(thermal_contact_one w ee).mpr xe,?_,?_⟩
  · intro ye
    have ne := ap_unique w yn ((thermal_contact_one w ee).mp ye)
    exact ri_two_live w two ((an_group w).single two ((ag_rows w am_refl ne am_refl).mp neg))
  intro z rz
  have zv := ap_linear w (ap_swap w ve am_star_zero) (am_one_right w rz) (am_zero_right w rz)
  have no : ¬ Q z v := fun hit => am_one_live w
    (ap_unique w ((thermal_contact_one w ee).mp hit) zv)
  exact ⟨fun zx => no ((zx v).mpr (w.1 _ _ vx)),fun zy => no ((zy v).mpr (w.1 _ _ vy))⟩

/-- Exchange two rows. The graph uses all representatives of each row. -/
def TraceOneSwap (Q : X → X → Prop) (x y a b : X) : Prop :=
  (SameRow Q a x ∧ SameRow Q b y) ∨ (SameRow Q a y ∧ SameRow Q b x) ∨
    (SameRow Q a b ∧ ¬ SameRow Q a x ∧ ¬ SameRow Q a y)

/-- The graph is symmetric. Its square is exactly the row identity,
    including when the original names have multiple representatives. -/
theorem trace_one_involution (w : rw_marked Q e o f M D P) (ne : ¬ SameRow Q x y) :
    let A := TraceOneSwap Q x y
    (∀ a b, A a b → A b a) ∧
    (∀ a b, (∃ c, A a c ∧ A c b) ↔ SameRow Q a b) := by
  intro A
  have rev : ∀ a b, A a b → A b a := by
    rintro a b (⟨ax,by'⟩|⟨ay,bx⟩|⟨ab,nx,ny⟩)
    · exact .inr (.inl ⟨by',ax⟩)
    · exact .inl ⟨bx,ay⟩
    exact .inr (.inr ⟨am_rev ab,fun bx => nx (am_trans ab bx),fun by' => ny (am_trans ab by')⟩)
  refine ⟨rev,?_⟩
  intro a b
  constructor
  · rintro ⟨c,ac,cb⟩
    rcases rev a c ac with ⟨cx,ay⟩|⟨cy,ax⟩|⟨ca,nx,ny⟩ <;>
      rcases cb with ⟨dx,by'⟩|⟨dy,bx⟩|⟨cb,mx,my⟩
    · exact am_trans ay (am_rev by')
    · exact False.elim (ne (am_trans (am_rev cx) dy))
    · exact False.elim (mx cx)
    · exact False.elim (ne (am_trans (am_rev dx) cy))
    · exact am_trans ax (am_rev bx)
    · exact False.elim (my cy)
    · exact False.elim (nx dx)
    · exact False.elim (ny dy)
    exact am_trans (am_rev ca) cb
  intro ab
  rcases hs_row_cases w a x with ax|nx
  · exact ⟨y,.inl ⟨ax,am_refl⟩,.inr (.inl ⟨am_refl,am_trans (am_rev ab) ax⟩)⟩
  rcases hs_row_cases w a y with ay|ny
  · exact ⟨x,.inr (.inl ⟨ay,am_refl⟩),.inl ⟨am_refl,am_trans (am_rev ab) ay⟩⟩
  exact ⟨a,.inr (.inr ⟨am_refl,nx,ny⟩),.inr (.inr ⟨ab,nx,ny⟩)⟩

/-- Changing an input representative preserves every forced output.
    The context can contain arbitrary other inputs. -/
theorem trace_one_move (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    {H : X → Prop} (xy : SameRow Q x y) :
    let T := thermal_rebuild_trace (PairedOutputs Q e o K L) H
    T x u z → T y u z := by
  intro T hit
  refine ⟨hit.1,?_⟩
  intro U uy uu
  let W := fun r => ∃ a, U a ∧ SameRow Q r a
  have move : ∀ {r s a b i}, SameRow Q r a → SameRow Q s b → K r s i → K a b i :=
    fun ra sb h => (kc _ _ _).mpr ((ac_move w ra sb am_refl).1 ((kc _ _ _).mp h))
  have matched : ∀ r, MatchedRows Q e o K L W r → MatchedRows Q e o K L U r := by
    rintro r ⟨ball,t,i,⟨a,ua,ta⟩,ti,ri⟩
    exact ⟨ball,a,i,ua,move ta ta ti,ri⟩
  rcases hit.2 W ⟨y,uy,xy⟩ ⟨u,uu,am_refl⟩ with
    ⟨r,s,⟨a,ua,ra⟩,⟨b,ub,sb⟩,h⟩|⟨r,s,mr,ms,h⟩
  · exact .inl ⟨a,b,ua,ub,move ra sb h⟩
  exact .inr ⟨r,s,matched r mr,matched s ms,h⟩

/-- Simultaneous transport in all three places. The transposition
    fixes every scalar row. Every possible output lies on that axis. -/
theorem trace_one_transport (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ne : ¬ SameRow Q x y)
    (off : ∀ z, Aligned Q e z → ¬ SameRow Q z x ∧ ¬ SameRow Q z y) :
    let F := PairedOutputs Q e o K L
    let H := F (SameRow Q e)
    let T := thermal_rebuild_trace F H
    let A := TraceOneSwap Q x y
    (∀ u z, T x u z ↔ H z) → (∀ u z, T y u z ↔ H z) →
    (∀ a b, Aligned Q e a → (A a b ↔ SameRow Q a b)) ∧
      ∀ a b c i j k, A a i → A b j → A c k → (T a b c ↔ T i j k) := by
  intro F H T A sx sy
  have flip : ∀ {i j z}, T i j z → T j i z :=
    fun h => ⟨h.1,fun _ uj ui => h.2 _ ui uj⟩
  have send : ∀ {a i b z}, A a i → T a b z → T i b z := by
    rintro a i b z (⟨_,iy⟩|⟨_,ix⟩|⟨ai,_⟩) h
    · exact trace_one_move w kc (am_rev iy) ((sy b z).mpr h.1)
    · exact trace_one_move w kc (am_rev ix) ((sx b z).mpr h.1)
    exact trace_one_move w kc ai h
  have fixed : ∀ a b, Aligned Q e a → (A a b ↔ SameRow Q a b) := by
    intro a b ra
    obtain ⟨nx,ny⟩ := off a ra
    refine ⟨?_,fun ab => .inr (.inr ⟨ab,nx,ny⟩)⟩
    rintro (⟨ax,_⟩|⟨ay,_⟩|⟨ab,_⟩)
    · exact False.elim (nx ax)
    · exact False.elim (ny ay)
    exact ab
  have first : PairedAfter Q e o K L e H := fun _ start next =>
    next o e _ (start o am_refl) (an_swap w ((rc_add_zero w am_refl).mpr am_refl))
  have out : ∀ {a b c k}, A c k → T a b c → T a b k := by
    intro a b c k ck h
    obtain ⟨_,cube⟩ := repeat_label w kc lp (thermal_pair_labels w kc first c h.1)
    have row := (fixed c k (cube_input w cube).2).mp ck
    refine ⟨thermal_stage_names w kc lp first h.1 row,?_⟩
    intro U ua ub
    rcases h.2 U ua ub with ⟨r,s,ur,us,hit⟩|⟨r,s,mr,ms,hit⟩
    · exact .inl ⟨r,s,ur,us,(kc _ _ _).mpr
        ((ac_move w am_refl am_refl row).1 ((kc _ _ _).mp hit))⟩
    exact .inr ⟨r,s,mr,ms,(lp _ _ _).mpr
      ((ac_move w am_refl am_refl row).2 ((lp _ _ _).mp hit))⟩
  have rev := (trace_one_involution w ne).1
  refine ⟨fixed,?_⟩
  intro a b c i j k ai bj ck
  exact ⟨fun h => out ck (flip (send bj (flip (send ai h)))),
    fun h => out (rev _ _ ck) (flip (send (rev _ _ bj) (flip (send (rev _ _ ai) h))))⟩

/-- Conclusions about the specified first trace. The permutation is
    witnessed on rows, without choosing a representative of any class. -/
def TraceOneObstruction (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  let F := PairedOutputs Q e o K L
  let H := F (SameRow Q e)
  let T := thermal_rebuild_trace F H
  (∀ a r, ap_value Q e o a a r → RadialLe Q e o e r →
    ∀ b z, T a b z ↔ H z) ∧
  ∃ i x y, IntrinsicSum Q e e i ∧ ap_value Q e o x x i ∧ ap_value Q e o y y i ∧
    ¬ SameRow Q x y ∧ Q x e ∧ ¬ Q y e ∧
    ¬ TableLabels K L x ∧ ¬ TableLabels K L y ∧
    (∀ b z, T x b z ↔ T y b z) ∧
    let A := TraceOneSwap Q x y
    A x y ∧ A e e ∧
    (∀ a b, A a b → A b a) ∧
    (∀ a b, (∃ c, A a c ∧ A c b) ↔ SameRow Q a b) ∧
    (∀ a b, Aligned Q e a → (A a b ↔ SameRow Q a b)) ∧
    (∀ a b c j k l, A a j → A b k → A c l → (T a b c ↔ T j k l)) ∧
    ∀ R : X → X → Prop, (∀ a b j k, A a j → A b k → (R a b ↔ R j k)) →
      ¬ Equivalent Q R

/-- No binary relation invariant under this first-trace symmetry agrees
    with contact. The failure already occurs with the unit held fixed. -/
theorem thermal_trace_one (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    TraceOneObstruction Q e o K L := by
  obtain ⟨i,x,y,two,xx,yy,xe,ny,off⟩ := trace_one_offsets w ee
  have ne : ¬ SameRow Q x y := fun xy => ny ((xy e).mp xe)
  have le : RadialLe Q e o e i := ⟨e,(ro_unit w).1,two⟩
  have sx := trace_one_saturates w ee kc lp xx le
  have sy := trace_one_saturates w ee kc lp yy le
  have label : ∀ z, TableLabels K L z → Aligned Q e z := by
    intro z hz
    obtain ⟨_,cube⟩ := repeat_label w kc lp hz
    exact (cube_input w cube).2
  obtain ⟨rev,square⟩ := trace_one_involution w ne
  obtain ⟨fixed,transport⟩ := trace_one_transport w kc lp ne off sx sy
  have swap : TraceOneSwap Q x y x y := .inl ⟨am_refl,am_refl⟩
  have unit := (fixed e e am_unit).mpr am_refl
  refine ⟨fun _ _ aa high => trace_one_saturates w ee kc lp aa high,
    i,x,y,two,xx,yy,ne,xe,ny,fun h => (off x (label x h)).1 am_refl,
    fun h => (off y (label y h)).2 am_refl,fun b z => (sx b z).trans (sy b z).symm,
    swap,unit,rev,square,fixed,transport,?_⟩
  intro R invariant eq
  exact ny ((eq y e).mpr ((invariant x e y e swap unit).mp ((eq x e).mp xe)))

/-- One replacement fails at every admissible unit of the original datum. -/
theorem thermal_trace_one_from_datum (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L,
      Origin Q o ∧ rax_solution Q e K L ∧
      TraceOneObstruction Q e o K L ∧ hs_member K L (TraceOneObstruction Q e o K L) := by
  obtain ⟨mark,all⟩ := polar_select given
  refine ⟨mark,?_⟩
  intro e ee
  have tables : ∃ K L, rax_solution Q e K L := ⟨_,_,(all e ee).1⟩
  obtain ⟨K,L,sol⟩ := tables
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have loss := thermal_trace_one w ee kc lp
  exact ⟨o,K,L,ra_origin w,sol,loss,(hs_member_rule sol _).mp loss⟩

/-- The closed model realizes the same obstruction. -/
theorem thermal_trace_one_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ TraceOneObstruction Q e o K L := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,tables,loss,_⟩ :=
    (thermal_trace_one_from_datum (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,zero,tables,loss⟩

#print axioms thermal_trace_one_from_datum
#print axioms thermal_trace_one_witness

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
