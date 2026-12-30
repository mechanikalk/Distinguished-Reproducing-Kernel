import ModelContact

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

/-! ## ReturnEntryDetect -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i k m x y z w : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P T : X → X → Prop}

/-- Produce the axis and an actual contact on it without any
choice of polarity or any return condition on products. -/
theorem ent_facts (h : cpx_base Q e o M) :
    Origin Q o ∧ e≠o ∧ pj_axis Q e o ∧ ∃ k, Radial Q e k ∧ Q e k := by
  have base := cpx_read h
  have zero := (rdr_geometry base).1
  obtain ⟨sym,step,_,_,_,_,_,_,_,keep⟩ := base
  have ne := ex_live_e sym step
  exact ⟨zero,fun eq => ne (eq.symm ▸ zero),(rg_keep_axis keep).1,
    (step.2.2 o e step.2.1).resolve_left (zero e)⟩

theorem ent_between (axis : pj_axis Q e o)
    (ra : Radial Q e a) (na : a≠o) (rb : Radial Q e b) (nb : b≠o) :
    ∃ P T, sc_pair Q P T ∧ P a b := by
  obtain ⟨⟨_,_,p,ea⟩,_⟩ := (axis _ ra).resolve_left na
  obtain ⟨⟨_,_,q,eb⟩,_⟩ := (axis _ rb).resolve_left nb
  exact ⟨_,_,sc_join (rb_shift_back p) q,e,ea,eb⟩

theorem ent_void (h : cpx_base Q e o M) (z : Origin Q x) :
    ∀ H J, pmv_pair Q H J → ¬ Chain H Q x y := by
  rintro H J p ⟨i,xi,iy⟩
  exact (sc_origin ((cpx_pairs h).1 H J p) xi).mp z y iy

/-- Every cell can be classified constructively as either having
a positive probe or giving no positive reading at all. -/
theorem ent_detect (h : cpx_base Q e o M) (x y : X) :
    (∃ H J, pmv_pair Q H J ∧ Chain H Q x y) ∨
      ∀ H J, pmv_pair Q H J → ¬ Chain H Q x y := by
  obtain ⟨zero,ne,axis,_⟩ := ent_facts h
  obtain ⟨a,D,d,xa,ea⟩ := (rdr_geometry (cpx_read h)).2.1.1 x
  obtain ⟨b,yb⟩ := d.left y
  have ra := co_radial axis ne ea
  rcases axis a ra with ao|⟨⟨_,_,p,pa⟩,pin⟩
  · exact .inr (ent_void h ((d.origin xa).mpr (ao.symm ▸ zero)))
  have na : a≠o := fun eq => ex_live_e h.1 h.2.1
    ((sc_origin p pa).mpr (eq.symm ▸ zero))
  obtain ⟨sym,step,f,_,q,_⟩ := pmx_restore h
  rcases pmx_decide sym step q b with ⟨k,rk,bk⟩|off
  · obtain ⟨_,_,m,ak⟩ := ent_between axis ra na rk (fun eq => zero b (eq ▸ sym _ _ bk))
    obtain ⟨z,zk⟩ := d.right k
    exact .inl ⟨_,_,pmv_of (ir_pair d.flip m),z,⟨a,k,xa,zk,ak⟩,
      (d.edge zk yb).mpr (sym _ _ bk)⟩
  right
  rintro H J m ⟨z,xz,zy⟩
  obtain ⟨w,zw⟩ := d.left z
  have pushed := ir_pair d ((cpx_pairs h).1 H J m)
  have aw : ir_push D H a w := ⟨x,z,xa,zw,xz⟩
  exact off w (co_radial axis ne ((pushed.1.2.2 aw e).mp ea)) ((d.edge yb zw).mp (sym _ _ zy))

end

/-! ## ReturnEntryPlus -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o h k u v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}

/-- Radial names are literal labels rather than row classes. -/
theorem ent_row_pin (h : cpx_base Q e o M) (ru : Radial Q e u)
    (row : SameRow Q u v) : v=u := by
  rcases (ent_facts h).2.2.1 _ ru with rfl|⟨_,pin⟩
  · obtain ⟨zero,only⟩ := cf_empty (rdr_geometry (cpx_read h)).2.2
    exact (only v).mp (fun k vk => zero k ((row k).mpr vk))
  exact pin v row

end

/-! ## ReturnMotionLab -/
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

/-- No distinguished scalar action is needed for reflection. It is
enough that some paired action moves the reference row. -/
theorem pmr_read (h : pmx_base Q e o M)
    (move : ¬ rb_still Q e) :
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

/-- An additional row disjoint from the reference row suffices.
It need only be distinct from the candidate origin. -/
theorem pmr_move (h : pmx_base Q e o M)
    (miss : ∃ a, a ≠ o ∧ ¬ ∃ z, Q e z ∧ Q a z) : ¬ rb_still Q e := by
  obtain ⟨sym,step,f,D,q,d,r,_⟩ := h
  have ne := pmx_live sym step
  have out := ge_off sym (pmv_live d ne) q
  obtain ⟨a,na,dis⟩ := miss
  obtain ⟨H,J,p,ea⟩ := (pmv_axis r a (.inr dis)).resolve_left na
  intro fixed
  have row := fixed _ _ (pmv_reflect sym (pmv_axis r) out p) _ ea
  exact ne fun t et => dis ⟨t,et,(row t).mp et⟩

theorem pmr_miss (h : cpx_base Q e o M) (r : rg_recur Q M) :
    ∃ a, a ≠ o ∧ ¬ ∃ z, Q e z ∧ Q a z := by
  have zero := (rdr_geometry (cpx_read h)).1
  obtain ⟨P,J,i,j,t,p,ei,je,it,jt⟩ := cpx_witness h r
  obtain ⟨upgrade,k,ek⟩ := cpx_pairs h
  obtain ⟨a,ra,ai⟩ := p.1.aligned ei
  rcases ra with rfl|miss
  · obtain ⟨b,rb,bj⟩ := (rb_shift_back (sc_swap h.1 (upgrade _ _ p))).1.aligned je
    rcases rb with rfl|miss
    · exact (jt ((bj t).mp ((ai t).mpr it))).elim
    obtain ⟨w,wk⟩ := p.1.2.1 k
    have jw := h.1 _ _ (((upgrade _ _ p).2.2 wk je).mpr (h.1 _ _ ek))
    exact ⟨j,fun eq => zero w (eq ▸ jw),fun ⟨u,eu,ju⟩ => miss ⟨u,eu,(bj u).mpr ju⟩⟩
  exact ⟨i,fun eq => zero t (eq ▸ it),fun ⟨u,eu,iu⟩ => miss ⟨u,eu,(ai u).mpr iu⟩⟩

end

/-! ## ReturnMotionStop -/
section
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A H T V : X → X → Prop}

theorem pmr_stage (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (ax : pj_axis Q e o) (z : Origin Q o)
    (proj : ∀ x y u v, M x u → M y v → Q x e → Q y e → sx_quiet Q f u → sx_quiet Q f v → SameRow Q x y)
    (joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y) :
    pmx_stage Q e o := by
  have ne := pmx_live sym step
  have nf : ¬ Origin Q f := fun h => ne ((d.origin fe).mp h)
  have away : e ≠ o := fun eq => ne (eq.symm ▸ z)
  have back := lc_transverse sym ax z q d fe
  have seen (x : X) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x :=
    fun t xt => z t ((joint x o ex fx (fun k _ => z k) (fun k _ => z k) t).mp xt)
  refine ⟨sym,z,ne,ax,pmx_turns sym step loc z ax d fe seen,ge_off sym nf q,f,nf,?_⟩
  intro x
  constructor
  · intro fx
    rcases pmx_decide sym step q x with ⟨t,rt,xt⟩|ex
    · obtain ⟨⟨_,_,p,et⟩,_⟩ := (ax t rt).resolve_left
        (fun eq => z x (eq ▸ sym _ _ xt))
      obtain ⟨a,ra,ea⟩ := (step.2.2 _ _ step.2.1).resolve_left (z e)
      obtain ⟨⟨_,_,h,ha⟩,_⟩ := (ax a ra).resolve_left
        (fun eq => z e (eq ▸ sym _ _ ea))
      obtain ⟨b,bx⟩ := p.2.1.2.1 x
      have be := sym _ _ ((p.2.2 et bx).mpr (sym _ _ xt))
      have fb := oc_quiet sym (rb_shift_back (sc_swap sym p)) bx fx
      have fa := oc_quiet sym h ha back
      have silent {i j} (ij : M i j) (fi : sx_quiet Q f i) : sx_quiet Q f j := by
        have sm := step.1.2.2 nf ij step.2.1
          (fun w rw => ⟨fun u => (fi w rw u).elim,fun u => (z w u).elim⟩)
        exact fun w rw h => back w rw ((sm w rw).mp h)
      obtain ⟨u,au⟩ := step.1.1 a
      obtain ⟨v,bv⟩ := step.1.1 b
      have ab := proj a b u v au bv (sym _ _ ea) be (silent au fa) (silent bv fb)
      exact (p.2.1.2.2 bx e).mp ⟨a,ra,ab⟩
    exact ⟨x,zero_axis (seen x ex fx),fun _ => Iff.rfl⟩
  intro ex
  rcases ax x (co_radial ax away ex) with eq|⟨⟨_,_,m,ex'⟩,_⟩
  · subst x
    exact fun t _ => z t
  exact oc_quiet sym m ex' back

theorem pmr_empty (h : pmx_base Q e o M)
    (move : Origin Q o) :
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
  have stage := pmr_stage sym step loc q v d.1 (rg_keep_axis keep).1 move proj joint
  have all : ∀ A, pmx_map Q A → Generation.Parallel Q A :=
    fun _ => pmx_reflect stage step.1 step.2.1
  have zero := stage.2.1
  have seen (x : X) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x :=
    fun z xz => zero z ((joint x o ex fx (fun k _ => zero k) (fun k _ => zero k) z).mp xz)
  exact ⟨cpx_restore ⟨sym,⟨all M step.1,step.2⟩,loc,f,D,q,v,d.1,seen,keep⟩,all⟩

/-- Outstanding stationary case. The shifted reference returns to
the origin candidate, which would have a positive contact. -/
theorem pmr_still (h : pmx_base Q e o M) (fixed : rb_still Q e) :
    ¬ Origin Q o ∧ M e o ∧ Q e e ∧ ¬ Q o o ∧
    (∀ x, Radial Q e x → x=e ∨ x=o) ∧
    ¬¬ ∃ D x, Bridge Q Q D ∧ D x o ∧ Q x e := by
  have p := pmr_exception h
  have miss := p.2.1
  have keep := h
  obtain ⟨sym,step,f,D,q,d,r,turn⟩ := h
  have ne := pmx_live sym step
  have out := ge_off sym (pmv_live d ne) q
  have ax : pj_axis Q e o := by
    apply And.left (rg_keep_axis (D:=D) ?_)
    intro a ra
    rcases r a ra with eq|⟨H,J',u,k⟩
    · exact .inl eq
    exact .inr ⟨H,J',pmv_reflect sym (pmv_axis r) out u,k⟩
  have axis (x : X) (rx : Radial Q e x) : x=e ∨ x=o := by
    rcases ax _ rx with eq|⟨⟨_,_,s,ex⟩,_⟩
    · exact .inr eq
    have same := fixed _ _ s _ ex
    exact .inl (rx.resolve_right fun t => ne fun w ew => t ⟨w,ew,(same _).mp ew⟩).symm
  have contact := (pmx_contact sym step q).2
  have no : ¬ Q o e := fun oe => (contact o e step.2.1).mp oe o (.inr miss) (sym _ _ oe)
  obtain ⟨t,rt,et⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  have te := (axis _ rt).resolve_right fun eq => no (eq ▸ sym _ _ et)
  have ee : Q e e := te ▸ et
  have live (zero : Origin Q o) : False := by
    have base := (pmr_empty keep zero).1
    have loop := (rdr_calibration (cpx_read base)).mpr ⟨Eq,e,sc_refl Q,rfl,ee⟩
    exact pmr_move keep (pmr_miss base loop) fixed
  have loc (k : X) (ek : Q e k) : ∃ T a, Bridge Q Q T ∧ T k a ∧ (a=e ∨ a=o) := by
    obtain ⟨u,ku⟩ := step.1.1 k
    obtain ⟨a,V,prep,ea,_⟩ := turn k u ku (sym _ _ ek)
    exact ⟨V,a,pmv_bridge sym (pmv_axis r) out prep,prep.1,axis a (co_radial ax p.1 ea)⟩
  obtain ⟨y,ey⟩ := step.1.1 e
  have yo : y=o := (axis y (.inr (fun hit =>
    live fun w ow => hit.elim fun z hz => by
      have eq := pmr_turnback sym step q ee axis miss ow loc ey
      exact miss ⟨z,hz.1,eq ▸ hz.2⟩))).resolve_left
      (fun eq => (contact _ _ ey).mp ee _ (.inl rfl) (eq.symm ▸ ee))
  subst y
  have oo := (contact e o ey).mp ee o (.inr miss)
  refine ⟨live,ey,ee,oo,axis,?_⟩
  intro bad
  have one (x : X) (xe : Q x e) : ∃ T, Bridge Q Q T ∧ T x e := by
    obtain ⟨T,a,h,xa,eq⟩ := loc x (sym _ _ xe)
    exact ⟨T,h,(eq.resolve_right fun ao => bad ⟨T,x,h,ao ▸ xa,xe⟩) ▸ xa⟩
  have two (x z : X) (ez : Q e z) (xz : Q x z) : ∃ T, Bridge Q Q T ∧ T x e := by
    obtain ⟨D,d,ze⟩ := one _ (sym _ _ ez)
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨T,m,ue⟩ := one u ((d.edge xu ze).mp xz)
    exact ⟨_,rr_compose d m,u,xu,ue⟩
  have only (x : X) (off : ¬ Q x x) : x=o := by
    refine (axis x (.inr ?_)).resolve_left (fun eq => off (eq.symm ▸ ee))
    rintro ⟨z,ez,xz⟩
    obtain ⟨_,d,xe⟩ := two x z ez xz
    exact off ((d.edge xe xe).mpr ee)
  apply live
  intro x ox
  have rx : Radial Q e x := by
    right
    rintro ⟨z,ez,xz⟩
    obtain ⟨_,d,xe⟩ := two x z ez xz
    obtain ⟨b,ob⟩ := d.left o
    have bo := only b (fun loop => oo ((d.edge ob ob).mpr loop))
    exact no (bo ▸ (d.edge ob xe).mp ox)
  exact (axis x rx).elim (fun eq => no (eq ▸ ox)) (fun eq => oo (eq ▸ ox))

end

/-! ## ReturnBareOrder -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A B H J P T : X → X → Prop}

/-- Extend one successful square to every input and every choice of names. -/
theorem ls_faithful (base : cpx_base Q e o M)
    (p : sc_pair Q H J) (r : sc_pair Q P T)
    (ei : H e i) (ej : P e j) (ij : SameRow Q i j)
    (xu : H x u) (xv : P x v) : SameRow Q u v := by
  have old := cpx_read base
  obtain ⟨zero,turns,_⟩ := rdr_geometry old
  obtain ⟨sym,step,_,f,D,q,d,fe,_,axis⟩ := old
  have ne := ex_live_e sym step
  have nf : ¬ Origin Q f := fun z => ne ((d.origin fe).mp z)
  exact co_faithful sym zero ne (rg_keep_axis axis).1
    (ge_off sym nf q) turns.1 p r ne ei ej ij xu xv

theorem ls_image (base : cpx_base Q e o M)
    (p : sc_pair Q P T) (eb : P e b) : Radial Q e b ∧ b≠o := by
  obtain ⟨zero,ne,axis,k,_,ek⟩ := ent_facts base
  exact ⟨co_radial axis ne (p.1.aligned eb),
    fun eq => (sc_origin p eb).mpr (eq.symm ▸ zero) _ ek⟩

/-- Only the first edge e → i of H must repeat at b. A witness may
    depend on b. No particular action from e to b is prescribed. -/
def ls_repeat (Q : X → X → Prop) (e o i : X) (H : X → X → Prop) :=
  ∀ b, Radial Q e b → b=o ∨
    ∃ P T c, pmv_pair Q P T ∧ P e b ∧ P i c ∧ H b c

theorem ls_commute (base : cpx_base Q e o M)
    (p : sc_pair Q H J) (ei : H e i) (rep : ls_repeat Q e o i H)
    (r : sc_pair Q P T) : rs_natural Q H P := by
  intro x y u v t xu xy yt uv
  obtain ⟨b,eb⟩ := r.1.1 e
  obtain ⟨rb,ne⟩ := ls_image base r eb
  obtain ⟨A,B,c,m,ae,ac,hc⟩ := (rep b rb).resolve_left ne
  obtain ⟨d,pd⟩ := r.1.1 i
  have cd := ls_faithful base ((cpx_pairs base).1 _ _ m) r ae eb (fun _ => Iff.rfl) ac pd
  exact ls_faithful base (sc_join r p) (sc_join p r) ⟨b,eb,hc⟩ ⟨i,ei,pd⟩ cd
    ⟨y,xy,yt⟩ ⟨u,xu,uv⟩

/-- Commutation on rows passes to the square, including with repeated names. -/
theorem ls_twice (p : sc_pair Q H J) (r : sc_pair Q P T)
    (h : rs_natural Q H P) : rs_natural Q (Chain H H) P := by
  rintro x y u v t ⟨a,xa,au⟩ xy ⟨b,yb,bt⟩ uv
  obtain ⟨c,ac⟩ := r.1.1 a
  obtain ⟨d,cd⟩ := p.1.1 c
  have bc := h xa xy yb ac
  have td := (ge_rows p bt cd).mp bc
  have dv := h au ac cd uv
  exact fun k => (td k).trans (dv k)

/-- A square reaching a generates the action of any other motion
    reaching a, up to indistinguishable names on every row. -/
theorem ls_promote (base : cpx_base Q e o M)
    (p : sc_pair Q H J) (ei : H e i) (ia : H i a) (rep : ls_repeat Q e o i H)
    (m : sc_pair Q A B) (ea : A e a)
    (r : sc_pair Q P T) : rs_natural Q A P := by
  intro x y u v t xu xy yt uv
  have hh := sc_join p p
  obtain ⟨c,xc⟩ := hh.1.1 x
  obtain ⟨d,yd⟩ := hh.1.1 y
  obtain ⟨w,cw⟩ := r.1.1 c
  have cu := ls_faithful base hh m ⟨i,ei,ia⟩ ea (fun _ => Iff.rfl) xc xu
  have td := ls_faithful base m hh ea ⟨i,ei,ia⟩ (fun _ => Iff.rfl) yt yd
  have dw := ls_twice p r (ls_commute base p ei rep r) xc xy yd cw
  have wv := (ge_rows r cw uv).mp cu
  exact fun k => (td k).trans ((dw k).trans (wv k))

end

/-! ## ReturnContactLabPin -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h k l x y w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {V : X → X → Prop}

/-- A positive reading on a turned direction is decidable before
using any reverse displacement or any common contact turn. -/
theorem rcl_detect (sym : ∀ x y, Q x y → Q y x)
    (step : pmx_step Q e o M) (q : sx_quiet Q e f)
    (b : Bridge Q Q D) (fe : D f e) (u : X) :
    (∃ t, Radial Q f t ∧ Q u t) ∨ sx_quiet Q f u := by
  obtain ⟨w,uw⟩ := b.left u
  rcases pmx_decide sym step q w with ⟨a,ra,wa⟩|off
  · obtain ⟨t,ta,_,rt⟩ := b.flip.ray fe ra
    exact .inl ⟨t,rt,(b.edge uw ta).mpr wa⟩
  right
  intro t rt hit
  obtain ⟨a,ta,_,ra⟩ := b.ray fe rt
  exact off a ra ((b.edge uw ta).mp hit)

/-- Under the existing frame, the only contact whose shifted
transverse reading is empty is the radial contact. -/
theorem rcl_pin (base : cpx_base Q e o M) (step : pmx_step Q e o M)
    (q : sx_quiet Q e f) (d : pmv_turn Q D f e) (r : pmv_keep Q e o D)
    (turn : ∀ x u, M x u → Q x e → ∃ a V, pmv_turn Q V x a ∧ Aligned Q e a ∧
      (sx_quiet Q f u → ∀ y v, M y v → Q y e → sx_quiet Q f v →
        ∃ b, pmv_turn Q V y b ∧ Aligned Q e b))
    (xu : M x u) (xe : Q x e) (fu : sx_quiet Q f u) :
    Radial Q e x := by
  obtain ⟨zero,ne,axis,k,rk,ek⟩ := ent_facts base
  have nf := pmv_live d (pmx_live base.1 step)
  have up : ∀ V a b, pmv_turn Q V a b → Bridge Q Q V :=
    fun _ _ _ => pmv_bridge base.1 (pmv_axis r) (ge_off base.1 nf q)
  have back := lc_transverse base.1 axis zero q (up _ _ _ d) d.1
  have ke := base.1 _ _ ek
  obtain ⟨⟨_,_,p,h⟩,_⟩ := (axis k rk).resolve_left (fun eq => zero e (eq ▸ ke))
  have fk := oc_quiet base.1 p h back
  obtain ⟨v,kv⟩ := step.1.1 k
  have silent : sx_quiet Q f v := by
    have same := step.1.2.2 nf kv step.2.1
      (fun w rw => ⟨fun a => (fk w rw a).elim,fun a => (zero w a).elim⟩)
    exact fun w rw hit => back w rw ((same w rw).mp hit)
  obtain ⟨a,V,g,ea,s⟩ := turn k v kv ke
  obtain ⟨b,l,eb⟩ := s silent x u xu xe fu
  have row := pmx_project r ke xe (up _ _ _ g) g.1 ea l.1 eb
  exact co_radial axis ne ⟨k,rk,row⟩

end

/-! ## ReturnSingleAxis -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a h i k m x y z w t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}
variable {H J : X → X → Prop}

/-- One shifted positive contact per radial label. -/
def sgl_axis (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J x y, pmv_pair Q H J ∧
    Chain H Q e x ∧ J x y ∧ ∀ z, Aligned Q e z → Q z y → z=a

theorem sgl_witness (p : pmv_pair Q H J) (hit : Chain H Q e x)
    (xy : J x y) (pin : ∀ z, Aligned Q e z → Q z y → z=a) :
    Chain H H e a ∧ Q a y ∧ ∀ z, SameRow Q a z → z=a := by
  obtain ⟨i,ei,ix⟩ := hit
  obtain ⟨z,iz⟩ := p.1.1 i
  have ez := (p.1.2.2 iz e).mp (p.1.aligned ei)
  have zy := p.2.2 iz xy ix
  obtain rfl := pin z ez zy
  refine ⟨⟨i,ei,iz⟩,zy,?_⟩
  intro w row
  obtain ⟨k,rk,kz⟩ := ez
  exact pin w ⟨k,rk,fun t => (kz t).trans (row t)⟩ ((row y).mp zy)

theorem sgl_reach (r : sgl_axis Q e o) :
    ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  intro a ra
  rcases r a ra with eq|⟨H,J,x,y,p,h,xy,pin⟩
  · exact .inl eq
  exact .inr ⟨_,_,pmv_join p p,(sgl_witness p h xy pin).1⟩

theorem sgl_distinct (sym : ∀ x y, Q x y → Q y x)
    (out : ¬ ∀ y, Aligned Q e y) (r : sgl_axis Q e o) : pj_axis Q e o := by
  intro a ra
  rcases r a ra with eq|⟨H,J,x,y,p,h,xy,pin⟩
  · exact .inl eq
  obtain ⟨ea,_,only⟩ := sgl_witness p h xy pin
  exact .inr ⟨⟨_,_,sc_double (pmv_reflect sym (sgl_reach r) out p),ea⟩,only⟩

theorem sgl_pin (h : cpx_base Q e o M) (p : sc_pair Q H J)
    (ea : Chain H H e a) (ek : Q e k) (kx : J k x) (xy : J x y) :
    Chain H Q e x ∧ ∀ z, Aligned Q e z → Q z y → z=a := by
  obtain ⟨_,ne,axis,_⟩ := ent_facts h
  have m := sc_double p
  have ay := (m.2.2 ea (show Chain J J k y from ⟨x,kx,xy⟩)).mp ek
  have ra := co_radial axis ne (m.1.aligned ea)
  have az {z} (ez : Aligned Q e z) :=
    total_aligned_flip ((m.1.2.2 ea z).mp (total_aligned_flip ez))
  obtain ⟨i,ei,_⟩ := ea
  exact ⟨⟨i,ei,(p.2.2 ei kx).mp ek⟩,fun _ ez zy => ent_row_pin h ra (ge_touch (az ez) ay zy)⟩

theorem sgl_required (h : cpx_base Q e o M) : sgl_axis Q e o := by
  obtain ⟨_,_,_,k,_,ek⟩ := ent_facts h
  obtain ⟨_,_,_,_,_,_,_,_,_,r⟩ := cpx_read h
  intro a ra
  rcases (rg_keep_axis r).2 a ra with eq|⟨H,J,p,_,ea⟩
  · exact .inl eq
  obtain ⟨x,kx⟩ := p.2.1.1 k
  obtain ⟨y,xy⟩ := p.2.1.1 x
  obtain ⟨hit,pin⟩ := sgl_pin h p ea ek kx xy
  exact .inr ⟨H,J,x,y,pmv_of p,hit,xy,pin⟩

end

/-! ## ReturnSingleStage -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d k m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J V : X → X → Prop}

/-- At this stage the transverse action is tested on positive
readings in just the reference row. -/
theorem sgl_stage (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (r : sgl_axis Q e o) (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (test : ∀ H J, pmv_pair Q H J → ∀ x u v, D e u → D x v → Chain H Q e x → Chain H Q u v)
    (loc : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (proj : ∀ x y u v, M x u → M y v → Q x e → Q y e →
      sx_quiet Q f u → sx_quiet Q f v → SameRow Q x y)
    (move : ¬ rb_still Q e) : cpx_base Q e o M := by
  have nf : ¬ Origin Q f := fun z => pmx_live sym step ((d.origin fe).mp z)
  have out := ge_off sym nf q
  have axis := sgl_distinct sym out r
  have joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x →
      sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
    intro x y ex fx ey fy
    obtain ⟨a,ax⟩ := step.1.2.1 x
    obtain ⟨b,by'⟩ := step.1.2.1 y
    have contact := (pmx_contact sym step q).2
    exact pmx_row sym step.1 ax by'
      (proj a b x y ax by' ((contact _ _ ax).mpr ex) ((contact _ _ by').mpr ey) fx fy)
  have stage := pmx_stage_of sym step loc q d fe axis move proj joint
  have zero := stage.2.1
  have lift : ex_shift Q e o M := ⟨pmx_reflect stage step.1 step.2.1 step.1,step.2⟩
  have seen (x : X) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x :=
    fun t xt => zero t ((joint x o ex fx (fun k _ => zero k) (fun k _ => zero k) t).mp xt)
  have rot := stage.2.2.2.2.1
  have st : co_stage Q e o := ⟨sym,zero,⟨M,lift⟩,rot,axis⟩
  obtain ⟨_,pin⟩ := rg_pin st q nf seen
  refine cpx_restore (rdr_restore sym lift zero ⟨rot,f,D,q,d,fe,rg_trials st q d fe pin ?_⟩)
  intro a ra
  rcases r a ra with eq|⟨H,J,x,y,p,hit,xy,only⟩
  · exact .inl eq
  have m := pmv_reflect sym (sgl_reach r) out p
  obtain ⟨u,eu⟩ := d.left e
  obtain ⟨v,xv⟩ := d.left x
  exact .inr ⟨H,J,m,(ent_overlap d m).mp ⟨e,x,u,v,eu,xv,hit,test H J p x u v eu xv hit⟩,
    (sgl_witness p hit xy only).1⟩

end

/-! ## ReturnStillImpossible -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j k l x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {H T U V : X → X → Prop}
variable {g : X}

/-- The joint silence class cannot be empty. If the partner o
meets g then e is silent at f. A common contact of e and g is
sent to a joint silence by the forward displacement. -/
theorem still_silence (sym : ∀ x y, Q x y → Q y x)
    (step : pmx_step Q e o M) (q : sx_quiet Q e f)
    (de : mt_st_dir Q e o) (fg : mt_st_dir Q f g)
    (axis : ∀ x, Radial Q e x → x=e ∨ x=o) :
    ¬¬ ∃ z, sx_quiet Q e z ∧ sx_quiet Q f z := by
  intro bad
  have oq := mt_st_quiet sym de de.2.1 de.2.2.1
  have of' : ¬ Q o f := fun of' => q o (.inr de.2.2.2.2.1) (sym _ _ of')
  have og := ((fg.2.2.2.2.2.2 o).resolve_left of').resolve_right (fun qo => bad ⟨o,oq,qo⟩)
  have eq := mt_st_quiet sym fg (x:=e) (fun ef => q e (.inl rfl) (sym _ _ ef))
    (fun eg => mt_st_disjoint sym de (sym _ _ eg) (sym _ _ og))
  have rg : Radial Q e g := by
    right
    rintro ⟨x,ex,gx⟩
    obtain ⟨y,xy⟩ := step.1.1 x
    have ey := (pmx_contact sym step q).2 x y xy |>.mp (sym _ _ ex)
    have fy := step.1.2.2 (fun zero => zero _ fg.1) step.2.1 xy
      (mt_st_both sym fg og (sym _ _ gx))
    exact bad ⟨y,ey,fun t rt yt => eq _ rt ((fy t rt).mpr yt)⟩
  exact (axis g rg).elim (fun r => de.2.1 (r ▸ og)) (fun r => de.2.2.1 (r ▸ og))

/-- The stationary case contradicts the two joint projection laws.
Recurrence and directional or normalization tests are not used. -/
theorem still_impossible (h : pmx_base Q e o M) : ¬ rb_still Q e := by
  intro fixed
  have miss := (pmr_exception h).2.1
  obtain ⟨_,eo,ee,oo,axis,exist⟩ := pmr_still h fixed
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
  apply exist
  rintro ⟨H,x,h,xo,xe⟩
  obtain ⟨t,et⟩ := h.left e
  have de : mt_st_dir Q e o := by
    refine ⟨ee,fun oe => miss ⟨e,ee,oe⟩,oo,⟨t,(h.edge xo et).mp xe⟩,miss,?_,?_⟩
    · intro i ri
      rcases axis i ri with rfl|rfl
      · exact .inl fun _ => Iff.rfl
      exact .inr fun _ => Iff.rfl
    intro i
    rcases pmx_decide sym step q i with ⟨z,rz,iz⟩|off
    · exact (axis z rz).elim (fun ze => .inl (ze ▸ iz)) (fun zo => .inr (.inl (zo ▸ iz)))
    exact .inr (.inr off)
  have rot {U : X → X → Prop} {a b : X} (p : Bridge Q Q U) (ea : U e a) (ob : U o b) :=
    still_rotation sym de step.1 eo step.2.1 h et ((h.edge xo et).mp xe) p ea ob
  have cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, still_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j := by
    intro i ei
    obtain ⟨u,_,v,iu,z,rz,row⟩ := loc i (sym _ _ ei)
    obtain ⟨_,p,fill⟩ := ex_bridge sym v
    have iz := fill _ _ _ iu (fun j => (row j).symm)
    rcases axis z rz with rfl|rfl
    · obtain ⟨b,bo⟩ := p.right o
      exact ⟨i,b,mt_st_bridge de p.flip iz bo,.inl rfl,rot p.flip iz bo⟩
    obtain ⟨a,ae⟩ := p.right e
    exact ⟨a,i,mt_st_bridge de p.flip ae iz,.inr rfl,rot p.flip ae iz⟩
  obtain ⟨j,jo⟩ := v.right o
  have fg := mt_st_bridge de v.flip d.1 jo
  have self : Bridge Q Q Eq :=
    ⟨fun w => ⟨w,rfl⟩,fun w => ⟨w,rfl⟩,by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  apply still_silence sym step q de fg axis
  rintro ⟨p,ep,fp⟩
  have iso (i) (a : Same Q e p i) (b : Same Q f p i) : SameRow Q p i :=
    joint p i ep fp (fun z rz iz => ep z rz ((a z rz).mpr iz))
      (fun z rz iz => fp z rz ((b z rz).mpr iz))
  apply still_free sym cover (rot self rfl rfl) de de fg p iso
  intro N s hold swing
  apply still_free sym cover (rot v.flip d.1 jo) de fg de p (fun i q p => iso i p q)
  intro T r keep move
  exact still_count sym cover de fg p iso r move keep s swing hold

end

/-! ## ReturnStillWeakRead -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {A H T U V : X → X → Prop}

/-- A blank partner gives the geometric seed even without the
test on products. -/
theorem still_weak_seed (h : still_weak Q e o M) (zero : Origin Q o) :
    cf_seed Q e o M ∧ ∀ A, pmx_map Q A → Generation.Parallel Q A := by
  have sym := h.1
  have step := h.2.1
  obtain ⟨f,D,q,d,fe,axis,loc,proj,joint⟩ := still_weak_supply h
  have stage := pmr_stage sym step loc q d fe axis zero proj joint
  have all : ∀ A, pmx_map Q A → Generation.Parallel Q A :=
    fun _ => pmx_reflect stage step.1 step.2.1
  have shift : ex_shift Q e o M := ⟨all M step.1,step.2⟩
  obtain ⟨_,_,ne,_,turns,_,k,nk,read⟩ := stage
  have g : co_stage Q e o := ⟨sym,zero,⟨M,shift⟩,turns,axis⟩
  have ke := (read e).mpr ⟨e,.inl rfl,fun _ => Iff.rfl⟩
  have ek := co_reverse g ne ke
  have line := co_propagate g nk (fun z => (read z).mp)
  exact ⟨⟨sym,shift,⟨⟨_,sc_layer (sc_twice Q e),⟨k,nk,ek,ke⟩,line⟩,axis⟩,turns,k,nk,ek⟩,all⟩

/-- On the putative two-label axis the identity action suffices
for the one nonexceptional label. Two comparisons isolate its row. -/
theorem still_weak_zero (h : still_weak Q e o M) (zero : Origin Q o)
    (axis : ∀ x, Radial Q e x → x=e ∨ x=o) (ee : Q e e) :
    pmx_base Q e o M := by
  obtain ⟨u,v,eu,ev,pin⟩ := rg_two (still_weak_seed h zero).1
  have ne := (still_weak_exception h).1
  obtain ⟨sym,step,f,D,q,d,r,turn⟩ := h
  obtain ⟨x,xf⟩ := d.2.1 f
  have test : co_overlap Q D Eq :=
    ⟨x,e,e,e,⟨f,⟨f,xf,rfl⟩,e,d.1,rfl⟩,⟨e,⟨f,xf,d.1⟩,e,rfl,rfl⟩,ee,ee⟩
  refine ⟨sym,step,f,D,q,d,?_,turn⟩
  intro a ra
  rcases axis a ra with eq|eq
  · subst a
    refine .inr ⟨Eq,Eq,pmv_of (sc_refl Q),test,?_⟩
    intro z hits
    exact ((r e (.inl rfl)).resolve_left ne).2 z
      (pin z (hits u u eu ⟨u,rfl,rfl⟩) (hits v v ev ⟨v,rfl,rfl⟩))
  exact .inl eq

theorem still_weak_stop (h : still_weak Q e o M) (fixed : rb_still Q e) :
    ¬ Origin Q o ∧ M e o ∧ Q e e ∧ ¬ Q o o ∧
    (∀ x, Radial Q e x → x=e ∨ x=o) ∧
    ¬¬ ∃ D x, Bridge Q Q D ∧ D x o ∧ Q x e := by
  have p := still_weak_exception h
  have miss := p.2.1
  have keep := h
  obtain ⟨sym,step,f,D,q,d,r,turn⟩ := h
  have ne := pmx_live sym step
  have out := ge_off sym (pmv_live d ne) q
  have ax := r
  have axis (x : X) (rx : Radial Q e x) : x=e ∨ x=o := by
    rcases ax _ rx with eq|⟨⟨_,_,s,ex⟩,_⟩
    · exact .inr eq
    have same := fixed _ _ s _ ex
    exact .inl (rx.resolve_right fun t => ne fun w ew => t ⟨w,ew,(same _).mp ew⟩).symm
  have contact := (pmx_contact sym step q).2
  have no : ¬ Q o e := fun oe => (contact o e step.2.1).mp oe o (.inr miss) (sym _ _ oe)
  obtain ⟨t,rt,et⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  have te := (axis _ rt).resolve_right fun eq => no (eq ▸ sym _ _ et)
  have ee : Q e e := te ▸ et
  have live (zero : Origin Q o) : False := still_impossible (still_weak_zero keep zero axis ee) fixed
  have loc (k : X) (ek : Q e k) : ∃ T a, Bridge Q Q T ∧ T k a ∧ (a=e ∨ a=o) := by
    obtain ⟨u,ku⟩ := step.1.1 k
    obtain ⟨a,V,prep,ea,_⟩ := turn k u ku (sym _ _ ek)
    exact ⟨V,a,pmv_bridge sym (still_weak_axis r) out prep,prep.1,axis a (co_radial ax p.1 ea)⟩
  obtain ⟨y,ey⟩ := step.1.1 e
  have yo : y=o := (axis y (.inr (fun hit =>
    live fun w ow => hit.elim fun z hz => by
      have eq := pmr_turnback sym step q ee axis miss ow loc ey
      exact miss ⟨z,hz.1,eq ▸ hz.2⟩))).resolve_left
      (fun eq => (contact _ _ ey).mp ee _ (.inl rfl) (eq.symm ▸ ee))
  subst y
  have oo := (contact e o ey).mp ee o (.inr miss)
  refine ⟨live,ey,ee,oo,axis,?_⟩
  intro bad
  have one (x : X) (xe : Q x e) : ∃ T, Bridge Q Q T ∧ T x e := by
    obtain ⟨T,a,h,xa,eq⟩ := loc x (sym _ _ xe)
    exact ⟨T,h,(eq.resolve_right fun ao => bad ⟨T,x,h,ao ▸ xa,xe⟩) ▸ xa⟩
  have two (x z : X) (ez : Q e z) (xz : Q x z) : ∃ T, Bridge Q Q T ∧ T x e := by
    obtain ⟨D,d,ze⟩ := one _ (sym _ _ ez)
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨T,m,ue⟩ := one u ((d.edge xu ze).mp xz)
    exact ⟨_,rr_compose d m,u,xu,ue⟩
  have only (x : X) (off : ¬ Q x x) : x=o := by
    refine (axis x (.inr ?_)).resolve_left (fun eq => off (eq.symm ▸ ee))
    rintro ⟨z,ez,xz⟩
    obtain ⟨_,d,xe⟩ := two x z ez xz
    exact off ((d.edge xe xe).mpr ee)
  apply live
  intro x ox
  have rx : Radial Q e x := by
    right
    rintro ⟨z,ez,xz⟩
    obtain ⟨_,d,xe⟩ := two x z ez xz
    obtain ⟨b,ob⟩ := d.left o
    have bo := only b (fun loop => oo ((d.edge ob ob).mpr loop))
    exact no (bo ▸ (d.edge ob xe).mp ox)
  exact (axis x rx).elim (fun eq => no (eq ▸ ox)) (fun eq => oo (eq ▸ ox))

theorem still_weak_impossible (h : still_weak Q e o M) : ¬ rb_still Q e := by
  intro fixed
  have miss := (still_weak_exception h).2.1
  obtain ⟨_,eo,ee,oo,axis,exist⟩ := still_weak_stop h fixed
  have sym := h.1
  have step := h.2.1
  obtain ⟨f,D,q,v,fe,_,loc,_,joint⟩ := still_weak_supply h
  apply exist
  rintro ⟨H,x,h,xo,xe⟩
  obtain ⟨t,et⟩ := h.left e
  have de : mt_st_dir Q e o := by
    refine ⟨ee,fun oe => miss ⟨e,ee,oe⟩,oo,⟨t,(h.edge xo et).mp xe⟩,miss,?_,?_⟩
    · intro i ri
      rcases axis i ri with rfl|rfl
      · exact .inl fun _ => Iff.rfl
      exact .inr fun _ => Iff.rfl
    intro i
    rcases pmx_decide sym step q i with ⟨z,rz,iz⟩|off
    · exact (axis z rz).elim (fun ze => .inl (ze ▸ iz)) (fun zo => .inr (.inl (zo ▸ iz)))
    exact .inr (.inr off)
  have rot {U : X → X → Prop} {a b : X} (p : Bridge Q Q U) (ea : U e a) (ob : U o b) :=
    still_rotation sym de step.1 eo step.2.1 h et ((h.edge xo et).mp xe) p ea ob
  have cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, still_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j := by
    intro i ei
    obtain ⟨u,_,v,iu,z,rz,row⟩ := loc i (sym _ _ ei)
    obtain ⟨_,p,fill⟩ := ex_bridge sym v
    have iz := fill _ _ _ iu (fun j => (row j).symm)
    rcases axis z rz with rfl|rfl
    · obtain ⟨b,bo⟩ := p.right o
      exact ⟨i,b,mt_st_bridge de p.flip iz bo,.inl rfl,rot p.flip iz bo⟩
    obtain ⟨a,ae⟩ := p.right e
    exact ⟨a,i,mt_st_bridge de p.flip ae iz,.inr rfl,rot p.flip ae iz⟩
  obtain ⟨j,jo⟩ := v.right o
  have fg := mt_st_bridge de v.flip fe jo
  have self : Bridge Q Q Eq :=
    ⟨fun w => ⟨w,rfl⟩,fun w => ⟨w,rfl⟩,by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  apply still_silence sym step q de fg axis
  rintro ⟨p,ep,fp⟩
  have iso (i) (a : Same Q e p i) (b : Same Q f p i) : SameRow Q p i :=
    joint p i ep fp (fun z rz iz => ep z rz ((a z rz).mpr iz))
      (fun z rz iz => fp z rz ((b z rz).mpr iz))
  apply still_free sym cover (rot self rfl rfl) de de fg p iso
  intro N s hold swing
  apply still_free sym cover (rot v.flip fe jo) de fg de p (fun i q p => iso i p q)
  intro T r keep move
  exact still_count sym cover de fg p iso r move keep s swing hold

end

/-! ## ReturnOnePaths -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d k x z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}
variable {A B H J P T : X → X → Prop}

/-- Equality at the reference determines both components on rows.
    Here the second component is read in reverse. -/
theorem op_mate (base : cpx_base Q e o M)
    (p : sc_pair Q A B) (q : sc_pair Q H J) (ea : A e a) (ha : H e a)
    (bx : B b x) (cx : J c x) : SameRow Q b c := by
  intro t
  obtain ⟨u,tu⟩ := p.1.1 t
  obtain ⟨v,tv⟩ := q.1.1 t
  have same := ls_faithful base p q ea ha (fun _ => Iff.rfl) tu tv
  exact (sc_swap base.1 p).2.2 bx tu |>.trans
    ((show Q x u ↔ Q x v from
      ⟨fun k => base.1 _ _ ((same _).mp (base.1 _ _ k)),
       fun k => base.1 _ _ ((same _).mpr (base.1 _ _ k))⟩).trans
      ((sc_swap base.1 q).2.2 cx tv).symm)

theorem op_replace (base : cpx_base Q e o M)
    (r : sc_pair Q P T) (p : sc_pair Q A B) (q : sc_pair Q H J)
    (ea : A e a) (ha : H e a) (path : op_path P A B e a) :
    op_path P H J e a := by
  obtain ⟨b,c,d,z,be,bc,cz,da,dz⟩ := path
  obtain ⟨b',be'⟩ := q.2.1.2.1 e
  obtain ⟨d',da'⟩ := q.2.1.2.1 a
  have back := rb_shift_back (sc_swap base.1 p)
  have rb := (ls_image base back (b:=b) be).1
  have rd := (ls_image base (sc_join p back) (b:=d) ⟨a,ea,da⟩).1
  obtain rfl := ent_row_pin base rb (op_mate base p q ea ha be be')
  obtain rfl := ent_row_pin base rd (op_mate base p q ea ha da da')
  obtain ⟨z',cz'⟩ := q.1.1 c
  have rz := (ls_image base (sc_join (sc_join back r) p) (b:=z) ⟨c,⟨_,be,bc⟩,cz⟩).1
  obtain rfl := ent_row_pin base rz (ls_faithful base p q ea ha (fun _ => Iff.rfl) cz cz')
  exact ⟨_,_,_,_,be',bc,cz',da',dz⟩

theorem op_from_read (base : cpx_base Q e o M) (r : sc_pair Q P T)
    (read : phl_read Q e P) (p : sc_pair Q A B) (ea : A e a) :
    op_path P A B e a := by
  obtain ⟨u,v,⟨c,⟨b,be,bc⟩,cu⟩,⟨a',ea',d,da,dv⟩,row⟩ := read A B p
  obtain rfl := ent_row_pin base (ls_image base p ea).1 (sc_row p ea ea')
  have back := rb_shift_back (sc_swap base.1 p)
  have ru := (ls_image base (sc_join (sc_join back r) p) (b:=u) ⟨c,⟨b,be,bc⟩,cu⟩).1
  obtain rfl := ent_row_pin base ru row
  exact ⟨_,_,_,_,be,bc,cu,da,dv⟩

end

/-! ## ReturnParallelLabDatum -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o h i j x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}
variable {A B J P T : X → X → Prop}

/-- The distinguishing motion and the product trial still use one
and the same pair. The displacement and its contact reading are
taken from the forward experiment. -/
def pmx_datum (Q : X → X → Prop) :=
  ∃ e o M, pmx_base Q e o M ∧ rg_recur Q M ∧
    ∃ P J i j t, pmv_pair Q P J ∧ P e i ∧ J j e ∧ Q i t ∧ ¬ Q j t ∧
    ∀ A B, pmv_pair Q A B →
      let T := fun x y => ∃ z, B z x ∧ P z y
      ∃ u v t, Chain T A e u ∧ Chain A T e v ∧ Q u t ∧ Q v t

theorem pmx_contact_iff : pmx_datum Q ↔ cpx_datum Q := by
  constructor
  · rintro ⟨e,o,M,h,r,P,J,i,j,t,p,ei,je,it,jt,test⟩
    exact ⟨e,o,M,(pmx_read h p ei je it jt).1,r,P,J,i,j,t,p,ei,je,it,jt,test⟩
  rintro ⟨e,o,M,h,r,test⟩
  exact ⟨e,o,M,pmx_restore h,r,test⟩

theorem pmx_exact : pmx_datum Q ↔ rdr_datum Q :=
  pmx_contact_iff.trans cpx_exact

end

/-! ## ReturnEntrySparse -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h i k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A B C G H J T V : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- This implication uses no model assumptions. The old test on
simultaneous motions propagates to all paired motions, on the original
incidence relation, regardless of which mark was used. -/
theorem ent_orders {X : Type} {R A B C D : X → X → Prop} {x y z : X}
    (ok : cpx_datum R) (a : sc_pair R A B) (c : sc_pair R C D)
    (ac : Chain A C x y) (ca : Chain C A x z) : SameRow R y z := by
  have k := cpx_exact.mp ok
  obtain ⟨e,o,M,h⟩ := k.2
  have frame := rdr_marked.mp h
  obtain ⟨symm,T,G,t,g⟩ := cf_marked.mp ⟨M,oc_forward frame⟩
  have process := (uc_before symm t g).mp
    ((oc_products frame).mp ((rdr_products frame).mp k.1))
  exact (lm_twist_row symm t).mp (uc_pairs process ((phl_pair symm t g).mp c)
    ((phl_pair symm t g).mp a) ac ca)

/-- The old oriented product test is equivalent to survival of one
positive entry for every two simultaneous motions. The entry can
be chosen anywhere and independently for each trial. -/
theorem ent_sparse (h : cpx_base Q e o M) (r : rg_recur Q M) :
    pmx_datum Q ↔
    ∀ D H, pmv_pair Q D D → pmv_pair Q H H → ent_survives Q D H := by
  have frame := cpx_marked.mp ⟨h,r⟩
  have compare := (rdr_products frame).trans (oc_products frame)
  have bridge {D} (d : sc_pair Q D D) : Bridge Q Q D :=
    ⟨d.1.1,d.1.2.1,fun a b => d.2.2 a b⟩
  constructor
  · intro ok D H d p
    have u := (cpx_pairs h).1 _ _ d
    have v := (cpx_pairs h).1 _ _ p
    exact (ent_overlap (bridge u) v).mpr (compare.mp (pmx_exact.mp ok).1 D H u v)
  intro all
  apply pmx_exact.mpr
  refine ⟨compare.mpr ?_,e,o,M,cpx_read h,r⟩
  intro D H d p
  exact (ent_overlap (bridge d) p).mp (all D H (pmv_of d) (pmv_of p))

/-- Every reading survives at every pair, including negative
comparisons, and row and column motions may now be different. -/
theorem ent_every (ok : pmx_datum Q) (d : pmv_pair Q D V) (p : pmv_pair Q H J)
    (xu : D x u) (yv : V y v) : Chain H Q x y ↔ Chain H Q u v := by
  have g := pmx_contact_iff.mp ok
  obtain ⟨e,o,M,base,_⟩ := g
  have b := (cpx_pairs base).1 _ _ d
  have m := (cpx_pairs base).1 _ _ p
  obtain ⟨a,xa⟩ := m.1.1 x
  obtain ⟨i,ai⟩ := b.1.1 a
  obtain ⟨w,uw⟩ := m.1.1 u
  exact (ent_exact b m xa ai uw).mpr
    (ent_orders (pmx_contact_iff.mp ok) m b ⟨a,xa,ai⟩ ⟨u,xu,uw⟩) y v yv

end

/-! ## ReturnEntryValue -/
section
variable {X : Type} {Q : X → X → Prop}
variable {m x y u v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {H J P T : X → X → Prop}

/-- Equality of entries as determined by all forward paired probes. -/
def ent_same (Q : X → X → Prop) (x y u v : X) :=
  ∀ H J, pmv_pair Q H J → (Chain H Q x y ↔ Chain H Q u v)

theorem ent_complete (ok : pmx_datum Q) (p : pmv_pair Q P T)
    (xu : P x u) (yv : T y v) : ent_same Q x y u v :=
  fun _ _ m => ent_every ok p m xu yv

end

/-! ## ReturnEntryDirection -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j m t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {G J P : X → X → Prop}

/-- The complete entry in one direction can differ from the reversed
entry even though the initial contact bit is symmetric. -/
theorem ent_directed (base : cpx_base Q e o M) (r : rg_recur Q M) :
    ∃ t, ¬ ent_same Q e t t e := by
  obtain ⟨P,J,i,j,t,p,ei,je,it,jt⟩ := cpx_witness base r
  have m := (cpx_pairs base).1 _ _ p
  refine ⟨t,fun eq => ?_⟩
  obtain ⟨a,ta,ae⟩ := (eq P J p).mp ⟨i,ei,it⟩
  exact jt (base.1 _ _ ((m.2.2 ta je).mpr ae))

theorem ent_active (h : pmx_base Q e o M) (dir : ∃ t, ¬ ent_same Q e t t e) :
    ¬ rb_still Q e := by
  intro still
  obtain ⟨sym,step,f,D,q,d,r,_⟩ := h
  have out := ge_off sym (pmv_live d (pmx_live sym step)) q
  obtain ⟨t,neq⟩ := dir
  apply neq
  intro P J p
  have m := pmv_reflect sym (pmv_axis r) out p
  obtain ⟨a,ea⟩ := m.1.1 e
  obtain ⟨b,tb⟩ := m.1.1 t
  obtain ⟨j,je⟩ := m.2.1.2.1 e
  have left := still _ _ m _ ea
  have right := still _ _ (rb_shift_back (sc_swap sym m)) _ je
  have rev : Q j t ↔ Q t j := ⟨sym _ _,sym _ _⟩
  exact (ent_row m ea).trans ((left t).symm.trans ((right t).trans
    (rev.trans ((m.2.2 tb je).trans (ent_row m tb).symm))))

theorem ent_diagonal (h : cpx_base Q e o M) :
    rg_recur Q M ↔ ∃ G, pmv_pair Q G G ∧ Chain G Q e e := by
  apply (rdr_calibration (cpx_read h)).trans
  constructor
  · rintro ⟨G,a,g,ea,i⟩
    exact ⟨G,pmv_of g,a,ea,h.1 _ _ i⟩
  rintro ⟨G,g,a,ea,i⟩
  exact ⟨G,a,(cpx_pairs h).1 G G g,ea,h.1 _ _ i⟩

end

/-! ## ReturnEntryKernel -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a h k m x y u t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}
variable {A B H J : X → X → Prop}

theorem ent_zero (h : cpx_base Q e o M) (rt : Radial Q e t)
    (off : ∀ H J, pmv_pair Q H J → ¬ Chain H Q e t) : t=o := by
  obtain ⟨zero,_,axis,k,rk,ek⟩ := ent_facts h
  rcases axis t rt with eq|⟨⟨A,_,p,et⟩,_⟩
  · exact eq
  obtain ⟨B,_,m,ek'⟩ := ((axis k rk).resolve_left
    (fun eq => zero e (eq ▸ h.1 _ _ ek))).1
  have q := sc_swap h.1 (sc_join (rb_shift_back m) p)
  obtain ⟨a,ea⟩ := q.1.1 e
  exact (off _ _ (pmv_of q) ⟨a,ea,(q.2.2 ea (show Chain (fun x y => B y x) A k t from ⟨e,ek',et⟩)).mp ek⟩).elim

theorem ent_pin (h : cpx_base Q e o M) (rt : Radial Q e t) (ru : Radial Q e u)
    (same : ent_same Q e t e u) : t=u := by
  obtain ⟨zero,_,axis,_⟩ := ent_facts h
  rcases ent_detect h e t with ⟨H,J,p,hit⟩|off
  · obtain ⟨a,ea,at'⟩ := hit
    have au := (ent_row ((cpx_pairs h).1 H J p) ea).mp
      ((same H J p).mp ⟨a,ea,at'⟩)
    have ta := h.1 _ _ at'
    have ua := h.1 _ _ au
    obtain ⟨⟨_,_,m,et⟩,pin⟩ := (axis t rt).resolve_left (fun eq => zero a (eq ▸ ta))
    obtain ⟨⟨_,_,n,eu⟩,_⟩ := (axis u ru).resolve_left (fun eq => zero a (eq ▸ ua))
    exact (pin _ (ge_touch (ge_same_direction m n et eu) ta ua)).symm
  exact (ent_zero h rt off).trans (ent_zero h ru
    (fun H J p hit => off H J p ((same H J p).mpr hit))).symm

end

/-! ## ReturnEntryPositive -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j m x y z u v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P T : X → X → Prop}

/-- Sharing just one positive probe forces agreement for every
probe, before the recurrence and product tests. -/
theorem ent_positive (base : cpx_base Q e o M) (p : pmv_pair Q P T)
    (xy : Chain P Q x y) (uv : Chain P Q u v) :
    ∀ H J, pmv_pair Q H J → Chain H Q x y → Chain H Q u v := by
  obtain ⟨a,xa,ay⟩ := xy
  obtain ⟨b,ub,bv⟩ := uv
  rintro H J test ⟨i,xi,iy⟩
  have m := (cpx_pairs base).1 _ _ p
  have n := (cpx_pairs base).1 _ _ test
  have row := ge_touch (ge_same_direction m n xa xi) ay iy
  obtain ⟨j,uj⟩ := test.1.1 u
  have old := cpx_read base
  obtain ⟨zero,turns,_⟩ := rdr_geometry old
  obtain ⟨sym,step,_,f,D,q,d,fe,_,r⟩ := old
  have ne := ex_live_e sym step
  have nf : ¬ Origin Q f := fun z => ne ((d.origin fe).mp z)
  have live : ¬ Origin Q x := fun h => (sc_origin m xa).mp h y ay
  have same := co_faithful sym zero ne (rg_keep_axis r).1 (ge_off sym nf q) turns.1
    m n live xa xi row ub uj
  exact ⟨j,uj,(same v).mp bv⟩

theorem ent_value (base : cpx_base Q e o M) (p : pmv_pair Q P T)
    (xy : Chain P Q x y) : ent_same Q x y u v ↔ Chain P Q u v :=
  ⟨fun a => (a _ _ p).mp xy,fun uv H J m =>
    ⟨ent_positive base p xy uv H J m,ent_positive base p uv xy H J m⟩⟩

/-- All the original positive cells represent just one value. -/
theorem ent_cell (base : cpx_base Q e o M) (xy : Q x y) :
    ent_same Q x y u v ↔ Q u v :=
  (ent_value base (pmv_of (sc_refl Q)) (ent_identity.mpr xy)).trans ent_identity

end

/-! ## ReturnEntryFrame -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {G H J V : X → X → Prop}

/-- The same cell comparison is used for the transverse test and
for the order of the two labels. The diagonal must have a simultaneous
positive probe. Neither a field nor a sign nor a phase is supplied. -/
def ent_frame (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_step Q e o M ∧
  (∃ f D, sx_quiet Q e f ∧ pmv_turn Q D f e ∧
    (∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧
      (∃ x y u v, D x u ∧ D y v ∧ Chain H Q x y ∧ ent_same Q x y u v) ∧
      ∀ z, (∀ u v, Chain H Q e u → J u v → Q z v) → z=a) ∧
    ∀ x u, M x u → Q x e → ∃ a V, pmv_turn Q V x a ∧ Aligned Q e a ∧
      (sx_quiet Q f u → ∀ y v, M y v → Q y e → sx_quiet Q f v →
        ∃ b, pmv_turn Q V y b ∧ Aligned Q e b)) ∧
  (∃ t, ¬ ent_same Q e t t e) ∧ (∃ G, pmv_pair Q G G ∧ Chain G Q e e)

/-- Expose the former pre-cycle conditions at the very same marks. -/
theorem ent_marked :
    ent_frame Q e o M ↔ cpx_base Q e o M ∧ rg_recur Q M := by
  constructor
  · rintro ⟨sym,step,⟨f,D,q,d,r,turn⟩,dir,diag⟩
    have keep : ent_keep Q e o D := by
      intro a ra
      rcases r a ra with eq|⟨H,J,p,⟨x,y,u,v,xu,yv,xy,c⟩,pin⟩
      · exact .inl eq
      exact .inr ⟨H,J,p,⟨x,y,u,v,xu,yv,xy,(c H J p).mp xy⟩,pin⟩
    have old := ent_base_iff.mp ⟨sym,step,f,D,q,d,keep,turn⟩
    have base := (pmr_read old (ent_active old dir)).1
    exact ⟨base,(ent_diagonal base).mpr diag⟩
  rintro ⟨base,r⟩
  obtain ⟨sym,step,f,D,q,d,test,turn⟩ := ent_base_iff.mpr (pmx_restore base)
  refine ⟨sym,step,⟨f,D,q,d,?_,turn⟩,ent_directed base r,(ent_diagonal base).mp r⟩
  intro a ra
  rcases test a ra with eq|⟨H,J,p,⟨x,y,u,v,xu,yv,xy,uv⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨H,J,p,⟨x,y,u,v,xu,yv,xy,(ent_value base p xy).mpr uv⟩,pin⟩

end

/-! ## ReturnEntryArithmetic -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o b x y : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}

theorem ent_origin (fr : ent_frame Q e o M) :
    ∃ D N, ((D=Eq ∧ N=M) ∨ (Q e e ∧ D=po_neg Q o ∧ N=Chain (po_neg Q o) M)) ∧
      sc_pair Q D D ∧ uc_base (ProbeHit Q D) e o N := by
  have cf := oc_forward (cpx_marked.mp (ent_marked.mp fr))
  rcases cf_cases cf with b|⟨ee,b⟩
  · exact ⟨Eq,M,.inl ⟨rfl,rfl⟩,sc_refl Q,cf_move_base (fun x y => (identity_probe x y).symm) b⟩
  exact ⟨_,_,.inr ⟨ee,rfl,rfl⟩,(cf_opposite (cf_unmarked cf).2.2.2).1,b⟩

end

/-! ## ReturnEntryDatum -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o a b d h k x y u v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H P T : X → X → Prop}

/-- Each simultaneous line symmetry must reproduce the entries on
one row. Values are obtained by probing the original incidence. -/
def ent_datum (Q : X → X → Prop) :=
  ∃ e o M, ent_frame Q e o M ∧
    ∀ D, pmv_pair Q D D → ∀ y u v, D e u → D y v → ent_same Q e y u v

theorem ent_mark_return (h : ent_frame Q e o M) :
    pmx_datum Q ↔
    ∀ D, pmv_pair Q D D → ∀ y u v, D e u → D y v → ent_same Q e y u v := by
  obtain ⟨base,r⟩ := ent_marked.mp h
  constructor
  · exact fun ok _ d _ _ _ eu yv => ent_complete ok d eu yv
  intro keep
  apply (ent_sparse base r).mpr
  intro D H d p
  obtain ⟨_,k,ek⟩ := cpx_pairs base
  obtain ⟨a,ea⟩ := p.1.1 e
  obtain ⟨y,ky⟩ := p.2.1.1 k
  obtain ⟨u,eu⟩ := d.1.1 e
  obtain ⟨v,yv⟩ := d.1.1 y
  have hit : Chain H Q e y := ⟨a,ea,p.2.2 ea ky ek⟩
  exact ⟨e,y,u,v,eu,yv,hit,(keep D d y u v eu yv H H p).mp hit⟩

theorem ent_iff : ent_datum Q ↔ pmx_datum Q := by
  constructor
  · rintro ⟨e,o,M,h,keep⟩
    exact (ent_mark_return h).mpr keep
  intro ok
  obtain ⟨e,o,M,b,r,_⟩ := pmx_contact_iff.mp ok
  have h := ent_marked.mpr ⟨b,r⟩
  exact ⟨e,o,M,h,(ent_mark_return h).mp ok⟩

theorem ent_all (ok : ent_datum Q) (p : pmv_pair Q P T)
    (xu : P x u) (yv : T y v) : ent_same Q x y u v :=
  ent_complete (ent_iff.mp ok) p xu yv

end

/-! ## ReturnEntryPush -/
section
variable {X : Type} {Q : X → X → Prop}
variable {d m x y z u v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {A B : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop}
variable {x' y' u' v' : Y}

/-- Pull one exact probe back through an incidence bridge. Its result
does not depend on which representative of the moved row was used. -/
theorem ent_pull_probe {A B : Y → Y → Prop} (d : Bridge Q R F)
    (dx : F x x') (dy : F y y') (p : sc_pair R A B) :
    Chain (ir_push (Reverse F) A) Q x y ↔ Chain A R x' y' := by
  obtain ⟨z',xz⟩ := p.1.1 x'
  obtain ⟨z,dz⟩ := d.right z'
  have step : ir_push (Reverse F) A x z := ⟨x',z',dx,dz,xz⟩
  exact (ent_row (ir_pair d.flip p) step).trans
    ((d.edge dz dy).trans (ent_row p xz).symm)

/-- Transport of an entry needs exact probes only at the destination. -/
theorem ent_push_same (d : Bridge Q R F)
    (dx : F x x') (dy : F y y') (du : F u u') (dv : F v v')
    (upgrade : ∀ A B, pmv_pair R A B → sc_pair R A B)
    (s : ent_same Q x y u v) : ent_same R x' y' u' v' := by
  intro A B p
  have m := upgrade _ _ p
  exact (ent_pull_probe d dx dy m).symm.trans
    ((s _ _ (pmv_of (ir_pair d.flip m))).trans (ent_pull_probe d du dv m))

end

/-! ## ReturnCentralMarked -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o h : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}

/-- Transfer the cycle from the original frame to its normalized table. -/
theorem zcn_transfer (h : cpx_base Q e o M) (r : rg_recur Q M)
    (s : sc_pair Q D D) (g : uc_base (ProbeHit Q D) e o N) :
    ent_datum Q ↔ uc_process (ProbeHit Q D) e o N := by
  have frame := cpx_marked.mp ⟨h,r⟩
  constructor
  · intro ok
    have prod := (rdr_products frame).mp (pmx_exact.mp (ent_iff.mp ok)).1
    exact (uc_before h.1 s g).mp ((oc_products frame).mp prod)
  intro result
  have tested := (uc_before h.1 s g).mpr result
  exact ent_iff.mpr (pmx_exact.mpr ⟨(rdr_products frame).mpr ((oc_products frame).mpr tested),
    e,o,M,cpx_read h,r⟩)

end

/-! ## ReturnPureLift -/
section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e o a b c d h i j k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {n g : X}
variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E F O : Y}
variable {C : Y → Y → Y → Prop} {A : Y → Y → Y → Y → Prop}

/-- Negating the column a second time reproduces the original incidence,
    including when a point has several names. -/
theorem pure_lift_neg (sym : ∀ x y, Q x y → Q y x)
    (pair : sc_pair Q (po_neg Q o) (po_neg Q o))
    (g : uc_base (ProbeHit Q (po_neg Q o)) e o N) :
    Equivalent Q (po_flip (ProbeHit Q (po_neg Q o)) o) := by
  intro x y
  constructor
  · intro h
    obtain ⟨z,n⟩ := pair.1.1 y
    exact ⟨z,(mi_sum sym pair).mpr n,(lm_undo sym pair g.1 n x).mpr h⟩
  rintro ⟨z,n,h⟩
  exact (lm_undo sym pair g.1 ((mi_sum sym pair).mp n) x).mp h

/-- Keep the original marks, both possible incidence readings and the
    uniqueness of the chart point belonging to each source name. -/
theorem pure_lift_chart (fr : ent_frame Q e o M) (ok : ent_datum Q) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      Start R E F O ∧ cor_roots R E F ∧ DistinctAxis Q e ∧ G e E ∧ G o O ∧
      (∀ {x a b}, G x a → G x b → a=b) ∧
      (Bridge Q R G ∨ Bridge Q (po_flip R O) G) := by
  obtain ⟨base,recur⟩ := ent_marked.mp fr
  obtain ⟨D,N,side,pair,g⟩ := ent_origin fr
  obtain ⟨Y,R,G,E,F,O,d,sep,dist,de,dz,p,anc⟩ := uc_plane g
  have proc := (zcn_transfer base recur pair g).mp ok
  have comm : Abelian R E F := uc_scalar proc d de dz sep p anc
  obtain ⟨_,_,z,_,neg,hit⟩ := anc
  have st : Start R E F O := ⟨weak_sketch_iff.mpr p,(commute_abelian p).mpr comm,
    (contact_iff p).mpr ⟨_,_,z,neg,hit⟩⟩
  refine ⟨Y,R,G,E,F,O,st,fun _ => uc_roots g d de dz sep p,?_,de,dz,
    fun a b => sep _ _ (d.same_row a b),?_⟩
  · exact fun r t => dist ((lm_twist_ray fr.1 pair).mpr r) ((lm_twist_row fr.1 pair).mpr t)
  rcases side with ⟨id,_⟩|⟨_,flip,_⟩
  · subst D
    exact .inl ⟨d.left,d.right,fun a b => (identity_probe _ _).symm.trans (d.edge a b)⟩
  subst D
  exact .inr ⟨d.left,d.right,fun a b =>
    (pure_lift_neg fr.1 pair g _ _).trans ((po_carry d dz).edge a b)⟩

/-- Read any chart table on names, without choosing representatives. -/
theorem pure_lift_table (single : ∀ {x a b}, G x a → G x b → a=b)
    (C : Y → Y → Y → Prop) : ∃ K, ir_carry G K C := by
  refine ⟨fun x y z => ∃ a b c, G x a ∧ G y b ∧ G z c ∧ C a b c,?_⟩
  intro x y z a b c u v w
  constructor
  · rintro ⟨i,j,k,h,l,m,r⟩
    exact single h u ▸ single l v ▸ single m w ▸ r
  exact fun r => ⟨a,b,c,u,v,w,r⟩

/-- The response cycle implements intrinsic negation on this same chart. -/
theorem pure_lift_cycle (st : Start R E F O) (r : rf_exact R A) :
    Equivalent (po_flip R O) (rf_other R A) := by
  have h := rf_rule_of st.1.spine st.from_contact (cx_ab st) r
  intro x y
  exact exists_congr fun _ => and_congr
    (rf_cycle_iff st.1.spine st.from_contact h).symm Iff.rfl

end

/-! ## ReturnContactLabSplit -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d k x y u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {G V : X → X → Prop}

/-- A single local test for a displacement. At the exceptional
contact k the identity turn suffices. All other contacts have a
positive transverse reading after the step and admit their own turn. -/
theorem rcl_split (base : cpx_base Q e o M) (step : pmx_step Q e o M)
    (q : sx_quiet Q e f) (d : pmv_turn Q D f e) (r : pmv_keep Q e o D)
    (turn : ∀ x u, M x u → Q x e → ∃ a V, pmv_turn Q V x a ∧ Aligned Q e a ∧
      (sx_quiet Q f u → ∀ y v, M y v → Q y e → sx_quiet Q f v →
        ∃ b, pmv_turn Q V y b ∧ Aligned Q e b))
    (g : pmv_pair Q G G) (ek : G e k) (ke : Q k e) (xu : M x u) :
    (∃ t, Radial Q e t ∧ Q u t) ∨ x=k ∨
      (Q x e ∧ ∃ t a V, Radial Q f t ∧ Q u t ∧ pmv_turn Q V x a ∧ Radial Q e a) := by
  obtain ⟨_,ne,axis,_⟩ := ent_facts base
  rcases step.2.2 _ _ xu with xe|pos
  · right
    have b := pmv_bridge base.1 (pmv_axis r)
      (ge_off base.1 (pmv_live d (pmx_live base.1 step)) q) d
    rcases rcl_detect base.1 step q b d.1 u with ⟨t,rt,ut⟩|off
    · obtain ⟨a,V,p,ea,_⟩ := turn _ _ xu xe
      exact .inr ⟨xe,t,a,V,rt,ut,p,co_radial axis ne ea⟩
    have rx := rcl_pin base step q d r turn xu xe off
    have rk := co_radial axis ne (g.1.aligned ek)
    exact .inl (ent_pin base rx rk ((ent_cell base (base.1 _ _ xe)).mpr (base.1 _ _ ke)))
  exact .inl pos

end

/-! ## ReturnSingleStep -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a h i m x y u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}
variable {V : X → X → Prop}

/-- A test on just one displacement. Every destination is detected
on one of the two directions, except for a calibrated axial source. -/
def sgl_step (Q : X → X → Prop) (e f : X) (M : X → X → Prop) :=
  ∀ x u, M x u →
    (∃ t, Radial Q e t ∧ Q u t) ∨ Q x e ∧
      ((Radial Q e x ∧ ent_same Q e e x x) ∨
        ∃ t a V, Radial Q f t ∧ Q u t ∧ Bridge Q Q V ∧ V x a ∧ Radial Q e a)

theorem sgl_project (r : sgl_axis Q e o) (xe : Q x t) (ye : Q y t)
    (rx : Radial Q e x) (ry : Radial Q e y) : SameRow Q x y := by
  have ex : Aligned Q e x := ⟨x,rx,fun _ => Iff.rfl⟩
  have ey : Aligned Q e y := ⟨y,ry,fun _ => Iff.rfl⟩
  rcases sgl_reach r x rx with rfl|⟨_,_,p,ex'⟩
  · rcases sgl_reach r y ry with rfl|⟨_,_,p,ey'⟩
    · exact fun _ => Iff.rfl
    exact ge_touch ((p.1.2.2 ey' _).mp (total_aligned_flip ex)) xe ye
  exact ge_touch (total_aligned_flip ((p.1.2.2 ex' _).mp (total_aligned_flip ey))) xe ye

theorem sgl_local (sym : ∀ x y, Q x y → Q y x)
    (m : pmx_map Q M) (oe : M o e) (q : sx_quiet Q e f)
    (r : sgl_axis Q e o) (test : sgl_step Q e f M) :
    pmx_step Q e o M ∧
    (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
    (∀ x y u v, M x u → M y v → Q x e → Q y e →
      sx_quiet Q f u → sx_quiet Q f v → SameRow Q x y) ∧
    (Origin Q o → ∀ x, M x o → ent_same Q e e x x) := by
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x u xu => (test x u xu).elim Or.inr (fun h => .inl h.1)⟩
  have part {x u} (xu : M x u) (xe : Q x e) :=
    ((test _ _ xu).resolve_left (fun ⟨t,rt,ut⟩ =>
      ((pmx_contact sym step q).2 _ _ xu).mp xe t rt ut)).2
  have axis {x u} (xu : M x u) (xe : Q x e) (fu : sx_quiet Q f u) :=
    (part xu xe).resolve_right (fun ⟨t,_,_,rt,ut,_⟩ => fu t rt ut)
  refine ⟨step,?_,?_,?_⟩
  · intro x xe
    obtain ⟨u,xu⟩ := m.1 x
    rcases part xu xe with ⟨rx,_⟩|⟨_,a,V,_,_,v,xa,ra⟩
    · exact ⟨x,Eq,⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
        by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,x,rx,fun _ => Iff.rfl⟩
    exact ⟨a,V,v,xa,a,ra,fun _ => Iff.rfl⟩
  · intro x y u v xu yv xe ye fu fv
    exact sgl_project r xe ye (axis xu xe fu).1 (axis yv ye fv).1
  intro zero x xo
  have xe := (step.2.2 _ _ xo).resolve_right (fun ⟨t,_,ot⟩ => zero t ot)
  exact (axis xo xe (fun t _ => zero t)).2

end

/-! ## ReturnPureAxis -/
section
open NativeIncidencePlane (Origin Radial Plus)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M N : X → X → Prop}
variable {s n g : X}
variable {r : X}
variable {Y : Type}
variable {J : Y}
variable {Z : Type}
variable {H : Y → Z → Prop}

/-- Right multiplication is a projective scaling on a commutative chart. -/
theorem pure_axis_scale (s : Start Q e f o) (i : RightScale Q e f a x y) :
    ProjectiveScale Q e a x y := by
  obtain ⟨_,_,_,_,g,u,v,t⟩ := i
  have p := s.1.spine
  exact (p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨(product_axes u).2,_,_,_,_,g,cx_ab s u,cx_ab s v,t⟩

theorem pure_axis_carry (p : Spine Q e f o) (i : ProjectiveScale Q e a x y)
    (l : Aligned Q k x) : Aligned Q k y := by
  rcases point_origin_split p k with z|n
  · exact ⟨y,.inr (fun ⟨t,v,_⟩ => z t v),fun _ => Iff.rfl⟩
  obtain ⟨_,u⟩ := along_scale p n l
  obtain ⟨_,v⟩ := p.product i.1 u.1
  exact pj_direction (pj_compose p u i v)

/-- Surjectivity rules out a zero multiplier since the unit has a preimage. -/
theorem pure_axis_line (s : Start Q e f o) (cover : Covers (RightScale Q e f a)) :
    LineMotion Q (RightScale Q e f a) := by
  obtain ⟨_,i⟩ := cover.2 e
  have p := s.1.spine
  have n : ¬ Origin Q a := fun z => p.unit ((pj_zero p z (pure_axis_scale s i)).symm ▸ p.origin)
  refine ⟨cover.1,cover.2,?_⟩
  intro x y h k
  have u := pure_axis_scale s h
  obtain ⟨_,_,_,v⟩ := undo_scale p u n
  exact ⟨pure_axis_carry p u,pure_axis_carry p v⟩

theorem pure_axis_pair (s : Start Q e f o) (ra : Radial Q e a) (na : ¬ Origin Q a) :
    ∃ b, sc_pair Q (RightScale Q e f a) (RightScale Q e f b) := by
  obtain ⟨b,u,v,w⟩ := pj_right_pair s.1.spine ra na
  refine ⟨b,pure_axis_line s u,pure_axis_line s v,?_⟩
  intro x y i j xi yj
  exact (identity_probe _ _).symm.trans
    ((w xi yj Eq (identity_dilation Q)).trans (identity_probe _ _))

theorem pure_axis (s : Start Q e f o) : pj_axis Q e o := by
  intro a ra
  have p := s.1.spine
  rcases p.split ra with z|n
  · exact .inl (p.pin z)
  obtain ⟨_,u⟩ := pure_axis_pair s ra n
  exact .inr ⟨⟨_,_,u,RightScale.axis p (p.unit_left ra)⟩,
    fun b l => p.axis ra (fun t => (l t).symm)⟩

theorem pure_axis_outside (s : Start Q e f o) : ¬ ∀ y, Aligned Q e y := by
  have p := s.1.spine
  intro all
  exact p.upright ((p.silent ((p.aligned_axis f).mp (all f)) p.high).symm ▸ p.origin)

theorem pure_axis_reflect (s : Start Q e f o) (m : pmv_pair Q M N) : sc_pair Q M N :=
  pmv_reflect (fun _ _ => s.1.spine.symmetric)
    (still_weak_axis (pure_axis s)) (pure_axis_outside s) m

/-- The two successive applications in the input's axial test are exactly
    the reason for taking a square root in the recovered chart. -/
theorem pure_sgl_axis (s : Start Q e f o) (roots : cor_roots Q e f) :
    sgl_axis Q e o := by
  have p := s.1.spine
  obtain ⟨_,k,_,_,_,ke⟩ := s.from_contact
  have ek := p.symmetric ke
  intro a ra
  rcases p.split ra with z|n
  · exact .inl (p.pin z)
  obtain ⟨r,rr⟩ := roots a ra
  have ri := (product_axes rr).1
  obtain ⟨b,g⟩ := pure_axis_pair s ri (Temperature.live_right p rr n)
  have er := RightScale.axis p (p.unit_left ri)
  have rsa := RightScale.axis p rr
  obtain ⟨x,kx⟩ := g.2.1.1 k
  obtain ⟨y,xy⟩ := g.2.1.1 x
  have rx := (g.2.2 er kx).mp ek
  have ay := (g.2.2 rsa xy).mp rx
  refine .inr ⟨_,_,x,y,pmv_of g,⟨r,er,rx⟩,xy,?_⟩
  intro z ez zy
  have rz := (g.1.2.2 er z).mp (total_aligned_flip ez)
  have az := total_aligned_flip ((g.1.2.2 rsa z).mp rz)
  exact (radial_row_pin p ra (ge_touch az ay zy)).symm

theorem pure_axis_iff (s : Start Q e f o) : sgl_axis Q e o ↔ cor_roots Q e f := by
  refine ⟨?_,pure_sgl_axis s⟩
  intro h a ra
  have p := s.1.spine
  rcases h a ra with eq|⟨H,J,x,y,m,hit,xy,pin⟩
  · subst a
    exact ⟨o,p.times_zero_left (zero_axis p.origin)⟩
  obtain ⟨r,er,rr⟩ := (sgl_witness m hit xy pin).1
  have g := pure_axis_reflect s m
  exact ⟨r,sc_product p g er ((p.aligned_axis r).mp (g.1.aligned er)) rr⟩

/-- A nonzero pairing supplies an incident label on the radial pencil.
    Use the captured opposite of the unit as the common contact level. -/
theorem pure_step_hit (s : Start Q e f o)
    (h : Projective.pairing Q e x k a) (na : ¬ Origin Q a) :
    ∃ t, Radial Q k t ∧ Q x t := by
  have p := s.1.spine
  obtain ⟨_,c,_,rc,_,ce⟩ := s.from_contact
  obtain ⟨i,ri,m,_⟩ := p.divide_right h.1 na rc
  obtain ⟨j,ij⟩ := adjoint_exists p ri
  have aj := (pair_hit p (line_pair p h.1 (ij.reverse p) (cx_ab s m))).mpr (p.symmetric ce)
  obtain ⟨_,_,_,w,d,ej,kw,_⟩ := scale_full p ij.1 k
  exact ⟨w,d.ray kw,(h.2 j w ⟨ij.1,_,w,d,ej,kw,fun _ => Iff.rfl⟩).mp aj⟩

theorem pure_test (s : Start Q e f o) (x : X) :
    (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x := by
  have p := s.1.spine
  obtain ⟨_,_,j,_⟩ := pair_value p x e
  rcases p.split j.1 with z|n
  · exact .inr ((Reproduction.silent_iff p p.unit).mpr (p.pin z ▸ j))
  exact .inl (pure_step_hit s j n)

/-- At the displacement into the blank row, every paired motion sends
    the two endpoints to an opposite pair. Their diagonal tests agree. -/
theorem pure_step_opposite (s : Start Q e f o)
    (neg : Plus Q e f e a o) : ent_same Q e e a a := by
  have p := s.1.spine
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  have reachable : ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
    intro a ra
    rcases pure_axis s a ra with z|⟨⟨_,_,m,u⟩,_⟩
    · exact .inl z
    exact .inr ⟨_,_,pmv_of m,u⟩
  have outside := ge_off sym p.upright
    (show sx_quiet Q e f from fun t r h => p.origin t ((p.high t r).mpr h))
  have en := (p.incidence.projective_plus p.moves _ _ _).mpr neg
  intro H J m
  have h := pmv_reflect sym reachable outside m
  have step {b c} (eb : H e b) (ac : H a c) : Q b e ↔ Q c a := by
    have ba := sc_product p h eb en.2.1 ac
    have rb := (product_axes ba).1
    have bc := p.left_dist neg (p.unit_right rb) ba (p.times_zero_right rb)
    exact (negate_bridge p).edge ((p.incidence.projective_plus p.moves _ _ _).mpr bc).2.2.2 en.2.2.2
  constructor
  · rintro ⟨b,eb,be⟩
    obtain ⟨_,ac⟩ := h.1.1 a
    exact ⟨_,ac,(step eb ac).mp be⟩
  rintro ⟨c,ac,ca⟩
  obtain ⟨_,eb⟩ := h.1.1 e
  exact ⟨_,eb,(step eb ac).mpr ca⟩

/-- The first coordinate of the shifted point either admits a radial
    contact or vanishes. In the latter case its second coordinate
    separates the transverse case from the blank-row displacement. -/
theorem pure_step (s : Start Q e f o) :
    sgl_step Q e f (IntrinsicSum Q e) := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨ee,ef⟩ := slot_axes p (p.incidence.axis p.origin re)
  intro x u xu
  obtain ⟨a,b,w⟩ := p.cover x
  obtain ⟨xe,xf⟩ := slot_axes p w
  obtain ⟨c,add⟩ := g.sum_exists p.origin re w.1
  rcases p.split add.1 with z|n
  · obtain rfl := p.pin z
    have ae := (anchor_edge p.incidence p.moves s.from_contact w.1).mpr ⟨_,p.origin,add⟩
    refine .inr ⟨(pair_hit p xe).mpr ae,?_⟩
    rcases p.split w.2.1 with h|m
    · obtain rfl := p.pin h
      obtain rfl := p.axis w.1 (p.labels w (p.row_zero w.1))
      exact .inl ⟨w.1,pure_step_opposite s add⟩
    have uf := add_first p xu ef xf (g.commute p.origin (g.plus_zero w.2.1 p.origin))
    obtain ⟨t,rt,ut⟩ := pure_step_hit s uf m
    obtain ⟨_,_,br,xy,ry⟩ := p.orbits.transitive x
    exact .inr ⟨t,_,_,rt,ut,br,xy,ry⟩
  exact .inl (pure_step_hit s (add_first p xu ee xe add) n)

end

/-! ## ReturnSingleTurn -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J U V : X → X → Prop}

/-- Test the transverse turn with the very same probes at every
cell. This follows from the old, per-target overlap tests. -/
theorem sgl_rotate (h : cpx_base Q e o M) (step : pmx_step Q e o M)
    (q : sx_quiet Q e f) (d : pmv_turn Q D f e) (r : pmv_keep Q e o D)
    (turn : ∀ x u, M x u → Q x e → ∃ a V, pmv_turn Q V x a ∧ Aligned Q e a ∧
      (sx_quiet Q f u → ∀ y v, M y v → Q y e → sx_quiet Q f v →
        ∃ b, pmv_turn Q V y b ∧ Aligned Q e b)) :
    Bridge Q Q D ∧ ∀ x y u v, D x u → D y v → ent_same Q x y u v := by
  have sym := h.1
  have nf := pmv_live d (pmx_live sym step)
  have out := ge_off sym nf q
  have up : ∀ V a b, pmv_turn Q V a b → Bridge Q Q V :=
    fun _ _ _ => pmv_bridge sym (pmv_axis r) out
  have bridge := up _ _ _ d
  obtain ⟨zero,_,axis,_⟩ := ent_facts h
  obtain ⟨_,rot,_⟩ := rdr_geometry (cpx_read h)
  have st : co_stage Q e o := ⟨sym,zero,⟨M,h.2.1⟩,rot.1,axis⟩
  have keep : rg_keep Q e o D := by
    intro a ra
    rcases r a ra with eq|⟨U,V,p,z⟩
    · exact .inl eq
    exact .inr ⟨U,V,(cpx_pairs h).1 _ _ p,z⟩
  have seen (x : X) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x := by
    obtain ⟨a,ax⟩ := step.1.2.1 x
    obtain ⟨b,bo⟩ := step.1.2.1 o
    have link := (pmx_contact sym step q).2
    have ae := (link _ _ ax).mpr ex
    have be := (link _ _ bo).mpr (fun t _ => zero t)
    obtain ⟨i,V,p,ei,c⟩ := turn a x ax ae
    obtain ⟨j,l,ej⟩ := c fx b o bo be (fun t _ => zero t)
    have row := pmx_project r ae be (up _ _ _ p) p.1 ei l.1 ej
    exact fun t xt => zero t ((pmx_row sym step.1 ax bo row t).mp xt)
  obtain ⟨_,pin⟩ := rg_pin st q nf seen
  have trial := rg_trials st q bridge d.1 pin (rg_keep_axis keep).2
  refine ⟨bridge,?_⟩
  intro x y u v xu yv H J p
  have m := (cpx_pairs h).1 H J p
  obtain ⟨i,xi⟩ := m.1.1 x
  obtain ⟨j,ij⟩ := bridge.left i
  obtain ⟨k,uk⟩ := m.1.1 u
  have row := mt_every st bridge trial m xu xi ij uk
  exact (ent_row m xi).trans ((bridge.edge ij yv).trans ((row v).trans (ent_row m uk).symm))

end

/-! ## ReturnSingleUnit -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o d h i j k x y z w u v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {G H J : X → X → Prop}

/-- Equality of two self-comparisons forces a simultaneous motion
at the axial contact, before testing any return of products. -/
theorem sgl_unit (h : cpx_base Q e o M) (rk : Radial Q e k) (ke : Q k e) :
    ent_same Q e e k k ↔ ∃ G, pmv_pair Q G G ∧ G e k := by
  obtain ⟨zero,_,axis,_⟩ := ent_facts h
  constructor
  · intro same
    obtain ⟨⟨H,J,p,ek⟩,_⟩ := (axis _ rk).resolve_left (fun eq => zero e (eq ▸ ke))
    obtain ⟨j,ej⟩ := p.2.1.1 e
    obtain ⟨i,ki,ik⟩ := (same H J (pmv_of p)).mp ⟨k,ek,ke⟩
    have other := sc_swap h.1 p
    have ij := (p.2.2 ki ej).mp ke
    have agree := ge_touch (ge_same_direction p other ek ej) (h.1 _ _ ik) (h.1 _ _ ij)
    have ne' : ¬ Origin Q e := fun z => z k (h.1 _ _ ke)
    obtain ⟨_,turns,_⟩ := rdr_geometry (cpx_read h)
    obtain ⟨sym,step,f,D,q,d,_⟩ := pmx_restore h
    have out := ge_off sym (pmv_live d (pmx_live sym step)) q
    refine ⟨H,⟨p.1,p.1,?_⟩,ek⟩
    intro x y u v xu yv xy
    obtain ⟨w,yw⟩ := p.2.1.1 y
    have row := co_faithful sym zero ne' axis out turns.1 p other ne' ek ej agree yv yw
    exact sym _ _ ((row u).mpr (sym _ _ ((p.2.2 xu yw).mp xy)))
  rintro ⟨G,g,ek⟩
  obtain ⟨i,ki⟩ := g.1.1 k
  exact (ent_value h g (show Chain G Q e e from ⟨k,ek,ke⟩)).mpr ⟨i,ki,g.2.2 ki ek ke⟩

/-- Only the two diagonal entries at a displacement into the blank row. -/
theorem sgl_calibrate (h : cpx_base Q e o M) :
    rg_recur Q M ↔ ∀ k, M k o → ent_same Q e e k k := by
  obtain ⟨zero,ne,axis,_⟩ := ent_facts h
  obtain ⟨sym,step,f,D,q,d,r,turn⟩ := pmx_restore h
  have contact {x} (xo : M x o) : Q x e :=
    (step.2.2 _ _ xo).resolve_right fun ⟨i,_,oi⟩ => zero i oi
  have radial {x} (xo : M x o) : Radial Q e x :=
    rcl_pin h step q d r turn xo (contact xo) (fun i _ => zero i)
  constructor
  · intro recur k ko
    obtain ⟨G,g,i,ei,ie⟩ := (ent_diagonal h).mp recur
    have ri := co_radial axis ne (g.1.aligned ei)
    obtain rfl := ent_pin h (radial ko) ri ((ent_cell h (sym _ _ (contact ko))).mpr (sym _ _ ie))
    exact (sgl_unit h (radial ko) ie).mpr ⟨G,g,ei⟩
  intro atZero
  obtain ⟨k,ko⟩ := step.1.2.1 o
  obtain ⟨G,g,ek⟩ := (sgl_unit h (radial ko) (contact ko)).mp (atZero k ko)
  exact (ent_diagonal h).mpr ⟨G,g,k,ek,contact ko⟩

end

/-! ## ReturnBareMotion -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o b d h k t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {r q : X}

/-- The source of a step into the distinguished label can itself
    be reached from the reference by a simultaneous motion. -/
def ws_motion (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  ∃ k G, M k o ∧ pmv_pair Q G G ∧ G e k

theorem ws_motion_at (b : cpx_base Q e o M) (ko : M k o) :
    ent_same Q e e k k ↔ ∃ G, pmv_pair Q G G ∧ G e k := by
  obtain ⟨_,step,f,D,q,d,r,turn⟩ := pmx_restore b
  have zero := (ent_facts b).1
  have ke := (step.2.2 _ _ ko).resolve_right (fun ⟨t,_,ot⟩ => zero t ot)
  have rk := rcl_pin b step q d r turn ko ke (fun t _ => zero t)
  exact sgl_unit b rk ke

/-- One such motion suffices. Every source returning to the
    distinguished label then has the full equality of readings. -/
theorem ws_motion_iff (b : cpx_base Q e o M) : ws_motion Q e o M ↔ rg_recur Q M := by
  obtain ⟨_,step,_⟩ := pmx_restore b
  constructor
  · rintro ⟨k,G,ko,p,ek⟩
    have ke := (step.2.2 _ _ ko).resolve_right
      (fun ⟨t,_,ot⟩ => (ent_facts b).1 t ot)
    exact (ent_diagonal b).mpr ⟨G,p,k,ek,ke⟩
  intro r
  obtain ⟨k,ko⟩ := step.1.2.1 o
  obtain ⟨G,p,ek⟩ := (ws_motion_at b ko).mp ((sgl_calibrate b).mp r k ko)
  exact ⟨k,G,ko,p,ek⟩

theorem ws_motion_all (b : cpx_base Q e o M) :
    ws_motion Q e o M ↔ ∀ k, M k o → ∃ G, pmv_pair Q G G ∧ G e k :=
  ((ws_motion_iff b).trans (sgl_calibrate b)).trans
    ⟨fun h k ko => (ws_motion_at b ko).mp (h k ko),
      fun h k ko => (ws_motion_at b ko).mpr (h k ko)⟩

end

/-! ## ReturnBareStep -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {g : X}
variable {r q : X}

/-- Detection at either axis, or a radial source. No equality of
    readings is imposed at any individual step. -/
def ws_step (Q : X → X → Prop) (e f : X) (M : X → X → Prop) :=
  ∀ x u, M x u →
    (∃ t, Radial Q e t ∧ Q u t) ∨ Q x e ∧
      (Radial Q e x ∨
        ∃ t a V, Radial Q f t ∧ Q u t ∧ Bridge Q Q V ∧ V x a ∧ Radial Q e a)

/-- One paired probe meets both diagonal entries for one source
    whose destination is the distinguished label. -/
def ws_positive (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  ∃ k H J, M k o ∧ pmv_pair Q H J ∧ Chain H Q e e ∧ Chain H Q k k

theorem ws_forget (step : sgl_step Q e f M) : ws_step Q e f M :=
  fun x u m => (step x u m).imp id (fun h => ⟨h.1,h.2.imp And.left id⟩)

theorem ws_local (sym : ∀ x y, Q x y → Q y x)
    (m : pmx_map Q M) (oe : M o e) (q : sx_quiet Q e f)
    (r : sgl_axis Q e o) (test : ws_step Q e f M) :
    pmx_step Q e o M ∧
    (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
    (∀ x y u v, M x u → M y v → Q x e → Q y e →
      sx_quiet Q f u → sx_quiet Q f v → SameRow Q x y) := by
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x u xu => (test x u xu).elim Or.inr (fun h => .inl h.1)⟩
  have part {x u} (xu : M x u) (xe : Q x e) :=
    ((test _ _ xu).resolve_left (fun ⟨t,rt,ut⟩ =>
      ((pmx_contact sym step q).2 _ _ xu).mp xe t rt ut)).2
  have axis {x u} (xu : M x u) (xe : Q x e) (fu : sx_quiet Q f u) :=
    (part xu xe).resolve_right (fun ⟨t,_,_,rt,ut,_⟩ => fu t rt ut)
  refine ⟨step,?_,?_⟩
  · intro x xe
    obtain ⟨u,xu⟩ := m.1 x
    rcases part xu xe with rx|⟨_,a,V,_,_,v,xa,ra⟩
    · exact ⟨x,Eq,⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
        by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,x,rx,fun _ => Iff.rfl⟩
    exact ⟨a,V,v,xa,a,ra,fun _ => Iff.rfl⟩
  · intro x y u v xu yv xe ye fu fv
    exact sgl_project r xe ye (axis xu xe fu) (axis yv ye fv)

theorem ws_weak (sym : ∀ x y, Q x y → Q y x) (m : pmx_map Q M)
    (oe : M o e) (r : sgl_axis Q e o) (q : sx_quiet Q e f)
    (d : Bridge Q Q D) (fe : D f e) (split : ws_step Q e f M) :
    still_weak Q e o M := by
  obtain ⟨step,loc,proj⟩ := ws_local sym m oe q r split
  have nf : ¬ Origin Q f := fun z => pmx_live sym step ((d.origin fe).mp z)
  refine ⟨sym,step,f,D,q,pmv_turn_of d fe,sgl_distinct sym (ge_off sym nf q) r,?_⟩
  intro x u xu xe
  obtain ⟨a,V,v,xa,ea⟩ := loc x xe
  refine ⟨a,V,pmv_turn_of v xa,ea,?_⟩
  intro fu y w yw ye fw
  have row := proj _ _ _ _ xu yw xe ye fu fw
  obtain ⟨b,yb⟩ := v.left y
  obtain ⟨i,ri,ia⟩ := ea
  have ab := (ir_push_row v xa yb).mp row
  exact ⟨b,pmv_turn_of v yb,i,ri,fun k => (ia k).trans (ab k)⟩

/-- The geometry of the displacement is available before calibration.
    A single shared reading therefore recovers every diagonal test. -/
theorem ws_positive_iff (b : cpx_base Q e o M) : ws_positive Q e o M ↔ rg_recur Q M := by
  obtain ⟨_,step,f,D,q,d,r,turn⟩ := pmx_restore b
  have zero := (ent_facts b).1
  constructor
  · rintro ⟨k,H,J,ko,p,a,h⟩
    have ke := (step.2.2 _ _ ko).resolve_right (fun ⟨t,_,ot⟩ => zero t ot)
    have rk := rcl_pin b step q d r turn ko ke (fun t _ => zero t)
    have same := (ent_value b p a).mpr h
    obtain ⟨G,g,ek⟩ := (sgl_unit b rk ke).mp same
    exact (ent_diagonal b).mpr ⟨G,g,k,ek,ke⟩
  intro recu
  obtain ⟨k,ko⟩ := step.1.2.1 o
  obtain ⟨G,g,a⟩ := (ent_diagonal b).mp recu
  exact ⟨k,G,G,ko,g,a,((sgl_calibrate b).mp recu k ko G G g).mp a⟩

end

/-! ## ReturnBareExchange -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o b i k t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}
variable {g : X}
variable {G J : X → X → Prop}

/-- The return source and the reference must be exchanged by
    the very same simultaneous motion. -/
theorem ws_motion_reverse (b : cpx_base Q e o M) (ko : M k o)
    (g : pmv_pair Q G G) (ek : G e k) : G k e := by
  obtain ⟨zero,ne,axis,_⟩ := ent_facts b
  obtain ⟨sym,step,_⟩ := pmx_restore b
  have ke := (step.2.2 _ _ ko).resolve_right
    (fun ⟨t,_,ot⟩ => zero t ot)
  obtain ⟨i,ki⟩ := g.1.1 k
  have al := (g.1.2.2 ki e).mp (g.1.aligned ek)
  have row := ge_touch al (sym _ _ ke) (g.2.2 ki ek ke)
  have eq := ((axis e (.inl rfl)).resolve_left ne).2 i row
  exact eq ▸ ki

/-- Equivalently one may use either half of a paired motion that
    exchanges the reference and the source. -/
theorem ws_exchange_iff (b : cpx_base Q e o M) :
    (∃ k G J, M k o ∧ pmv_pair Q G J ∧ G e k ∧ G k e) ↔ ws_motion Q e o M := by
  constructor
  · rintro ⟨k,G,J,ko,g,ek,ke⟩
    obtain ⟨sym,step,_⟩ := pmx_restore b
    have hit := (step.2.2 _ _ ko).resolve_right
      (fun ⟨t,_,ot⟩ => (ent_facts b).1 t ot)
    exact (ws_motion_iff b).mpr ((ws_positive_iff b).mp
      ⟨k,G,J,ko,g,⟨k,ek,hit⟩,⟨e,ke,sym _ _ hit⟩⟩)
  rintro ⟨k,G,ko,g,ek⟩
  exact ⟨k,G,G,ko,g,ek,ws_motion_reverse b ko g ek⟩

end

/-! ## ReturnBarePeriod -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o d i k m z t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {G H J : X → X → Prop}

/-- The preimage of the named origin must lie on the reference axis.
    This is obtained before using any unit or recurrence law. -/
theorem ls_incoming (base : cpx_base Q e o M) (ko : M k o) :
    Radial Q e k ∧ k≠o := by
  obtain ⟨_,step,f,D,q,d,r,turn⟩ := pmx_restore base
  have z := (ent_facts base).1
  have ke := (step.2.2 _ _ ko).resolve_right (fun ⟨t,_,ot⟩ => z t ot)
  exact ⟨rcl_pin base step q d r turn ko ke (fun t _ => z t),
    fun eq => z _ (eq ▸ ke)⟩

/-- A motion reaching an incoming point must take it back to the
    unit. This is a statement about the actual names. -/
theorem ls_reverse (base : cpx_base Q e o M) (rec : rg_recur Q M)
    (ko : M k o) (m : pmv_pair Q H J) (ek : H e k) : H k e := by
  obtain ⟨G,p,eg⟩ := (ws_motion_all base).mp ((ws_motion_iff base).mpr rec) k ko
  have ge := ws_motion_reverse base ko p eg
  obtain ⟨t,kt⟩ := m.1.1 k
  have row := ls_faithful base ((cpx_pairs base).1 _ _ p)
    ((cpx_pairs base).1 _ _ m) eg ek (fun _ => Iff.rfl) ge kt
  obtain ⟨_,ne,axis,_⟩ := ent_facts base
  have eq := ((axis _ (.inl rfl)).resolve_left ne).2 t row
  exact eq ▸ kt

/-- The calibration is precisely a closed four-step walk using
    a square root that already reaches the incoming point. -/
theorem ls_period_iff (base : cpx_base Q e o M)
    (ko : M k o) (m : pmv_pair Q H J) (ei : H e i) (ik : H i k) :
    rg_recur Q M ↔ Chain H H k e :=
  ⟨fun r => ls_reverse base r ko (pmv_join m m) ⟨i,ei,ik⟩,
    fun ke => (ws_motion_iff base).mp ((ws_exchange_iff base).mp
      ⟨k,_,_,ko,pmv_join m m,⟨i,ei,ik⟩,ke⟩)⟩

end

/-! ## ReturnSingleFrame -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d k m x y u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {G H J V : X → X → Prop}

def sgl_row (Q : X → X → Prop) (e : X) (D : X → X → Prop) :=
  ∀ x u v, D e u → D x v → ent_same Q e x u v

def sgl_frame (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧ sgl_axis Q e o ∧
  ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ sgl_row Q e D ∧ sgl_step Q e f M

theorem sgl_forward (frame : ent_frame Q e o M) : sgl_frame Q e o M := by
  have base := (ent_marked.mp frame).1
  obtain ⟨sym,step,⟨f,D,q,d,r,turn⟩,_,G,g,k,ek,ke⟩ := frame
  have test : ent_keep Q e o D := by
    intro a ra
    rcases r a ra with eq|⟨H,J,p,⟨x,y,u,v,xu,yv,xy,c⟩,pin⟩
    · exact .inl eq
    exact .inr ⟨H,J,p,⟨x,y,u,v,xu,yv,xy,(c H J p).mp xy⟩,pin⟩
  have prior := (ent_local sym step q d).mp test
  obtain ⟨bridge,all⟩ := sgl_rotate base step q d prior turn
  have out := ge_off sym (pmv_live d (pmx_live sym step)) q
  refine ⟨sym,step.1,step.2.1,sgl_required base,f,D,q,bridge,d.1,all e,?_⟩
  intro x u xu
  rcases rcl_split base step q d prior turn g ek ke xu with pos|eq|⟨xe,t,a,V,rt,ut,p,ra⟩
  · exact .inl pos
  · subst x
    obtain ⟨_,ne,axis,_⟩ := ent_facts base
    have rk := co_radial axis ne (g.1.aligned ek)
    exact .inr ⟨ke,.inl ⟨rk,(sgl_unit base rk ke).mpr ⟨G,g,ek⟩⟩⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,rt,ut,pmv_bridge sym (pmv_axis prior) out p,p.1,ra⟩⟩

theorem sgl_upgrade (fr : sgl_frame Q e o M) (move : ¬ rb_still Q e) :
    ent_frame Q e o M := by
  obtain ⟨sym,m,oe,r,f,D,q,d,fe,test,split⟩ := fr
  obtain ⟨step,loc,proj,cal⟩ := sgl_local sym m oe q r split
  have b := sgl_stage sym step r q d fe
    (fun H J p x u v eu xv => (test x u v eu xv H J p).mp) loc proj move
  exact ent_marked.mpr ⟨b,(sgl_calibrate b).mpr (cal (ent_facts b).1)⟩

end

/-! ## ReturnBareTurn -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h k m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J : X → X → Prop}

/-- Every nonexceptional radial label needs only one of its own shifted
    contacts to survive the transverse move. -/
def wt_axis (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J x y, pmv_pair Q H J ∧ Chain H Q e x ∧ J x y ∧
    (∀ z, Aligned Q e z → Q z y → z=a) ∧ ∃ u v, D e u ∧ D x v ∧ Chain H Q u v

theorem wt_forget (r : wt_axis Q e o D) : sgl_axis Q e o := by
  intro a ra
  rcases r a ra with eq|⟨_,_,_,_,p,h,y,k,_⟩
  · exact .inl eq
  exact .inr ⟨_,_,_,_,p,h,y,k⟩

theorem wt_required (r : sgl_axis Q e o) (d : Bridge Q Q D) (test : sgl_row Q e D) :
    wt_axis Q e o D := by
  intro a ra
  rcases r a ra with eq|⟨H,J,x,y,p,h,xy,k⟩
  · exact .inl eq
  obtain ⟨u,eu⟩ := d.left e
  obtain ⟨v,xv⟩ := d.left x
  exact .inr ⟨H,J,x,y,p,h,xy,k,u,v,eu,xv,(test x u v eu xv H J p).mp h⟩

/-- More generally an overlap anywhere suffices for a paired motion
    whose square sends the unit to the label. -/
theorem wt_overlap (sym : ∀ x y, Q x y → Q y x)
    (m : pmx_map Q M) (oe : M o e) (r : sgl_axis Q e o)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e) (split : ws_step Q e f M)
    (test : ∀ a, Radial Q e a → a=o ∨
      ∃ H J, pmv_pair Q H J ∧ ent_survives Q D H ∧ Chain H H e a) : cpx_base Q e o M := by
  obtain ⟨step,loc,proj⟩ := ws_local sym m oe q r split
  have move := still_weak_impossible (ws_weak sym m oe r q d fe split)
  have nf : ¬ Origin Q f := fun z => pmx_live sym step ((d.origin fe).mp z)
  have out := ge_off sym nf q
  have axis := sgl_distinct sym out r
  have joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x →
      sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
    intro x y ex fx ey fy
    obtain ⟨a,ax⟩ := step.1.2.1 x
    obtain ⟨b,by'⟩ := step.1.2.1 y
    have contact := (pmx_contact sym step q).2
    exact pmx_row sym step.1 ax by'
      (proj a b x y ax by' ((contact _ _ ax).mpr ex) ((contact _ _ by').mpr ey) fx fy)
  have stage := pmx_stage_of sym step loc q d fe axis move proj joint
  have zero := stage.2.1
  have lift : ex_shift Q e o M := ⟨pmx_reflect stage step.1 step.2.1 step.1,step.2⟩
  have seen (x : X) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x :=
    fun t xt => zero t ((joint x o ex fx (fun k _ => zero k) (fun k _ => zero k) t).mp xt)
  have rot := stage.2.2.2.2.1
  have st : co_stage Q e o := ⟨sym,zero,⟨M,lift⟩,rot,axis⟩
  obtain ⟨_,pin⟩ := rg_pin st q nf seen
  refine cpx_restore (rdr_restore sym lift zero ⟨rot,f,D,q,d,fe,rg_trials st q d fe pin ?_⟩)
  intro a ra
  rcases test a ra with eq|⟨H,J,p,h,ea⟩
  · exact .inl eq
  have v := pmv_reflect sym (sgl_reach r) out p
  exact .inr ⟨H,J,v,(ent_overlap d v).mp h,ea⟩

theorem wt_stage (sym : ∀ x y, Q x y → Q y x)
    (m : pmx_map Q M) (oe : M o e) (r : wt_axis Q e o D)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e) (split : ws_step Q e f M) :
    cpx_base Q e o M := by
  apply wt_overlap sym m oe (wt_forget r) q d fe split
  intro a ra
  rcases r a ra with eq|⟨H,J,x,y,p,h,xy,k,u,v,eu,xv,uv⟩
  · exact .inl eq
  exact .inr ⟨H,J,p,⟨e,x,u,v,eu,xv,h,uv⟩,(sgl_witness p h xy k).1⟩

end

/-! ## ReturnBareTurnFull -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j k m x y z u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J : X → X → Prop}

/-- The tested transverse map itself preserves every paired reading on
    every pair of inputs. Only one positive overlap per radial label
    enters the proof. The preserved contact need not use the unit row. -/
theorem wt_every (sym : ∀ x y, Q x y → Q y x)
    (m : pmx_map Q M) (oe : M o e) (r : sgl_axis Q e o)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e) (split : ws_step Q e f M)
    (test : ∀ a, Radial Q e a → a=o ∨
      ∃ H J, pmv_pair Q H J ∧ ent_survives Q D H ∧ Chain H H e a) :
    ∀ x y u v, D x u → D y v → ent_same Q x y u v := by
  have h := wt_overlap sym m oe r q d fe split test
  obtain ⟨step,_,proj⟩ := ws_local sym m oe q r split
  have nf : ¬ Origin Q f := fun z => pmx_live sym step ((d.origin fe).mp z)
  obtain ⟨zero,_,axis,_⟩ := ent_facts h
  obtain ⟨_,rot,_⟩ := rdr_geometry (cpx_read h)
  have st : co_stage Q e o := ⟨sym,zero,⟨M,h.2.1⟩,rot.1,axis⟩
  have seen (x : X) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x := by
    obtain ⟨a,ax⟩ := m.2.1 x
    obtain ⟨b,bo⟩ := m.2.1 o
    have contact := (pmx_contact sym step q).2
    have ae := (contact _ _ ax).mpr ex
    have be := (contact _ _ bo).mpr (fun t _ => zero t)
    have row := proj _ _ _ _ ax bo ae be fx (fun t _ => zero t)
    exact fun t xt => zero t ((pmx_row sym m ax bo row t).mp xt)
  obtain ⟨_,pin⟩ := rg_pin st q nf seen
  have trial : co_trials Q e o D := by
    apply rg_trials st q d fe pin
    intro a ra
    rcases test a ra with eq|⟨H,J,p,hit,ea⟩
    · exact .inl eq
    have v := (cpx_pairs h).1 H J p
    exact .inr ⟨H,J,v,(ent_overlap d v).mp hit,ea⟩
  intro x y u v xu yv H J p
  have pair := (cpx_pairs h).1 H J p
  obtain ⟨i,xi⟩ := pair.1.1 x
  obtain ⟨j,ij⟩ := d.left i
  obtain ⟨k,uk⟩ := pair.1.1 u
  have row := mt_every st d trial pair xu xi ij uk
  exact (ent_row pair xi).trans ((d.edge ij yv).trans ((row v).trans (ent_row pair uk).symm))

theorem wt_restore (sym : ∀ x y, Q x y → Q y x)
    (m : pmx_map Q M) (oe : M o e) (r : wt_axis Q e o D)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e) (split : ws_step Q e f M) :
    ∀ x y u v, D x u → D y v → ent_same Q x y u v := by
  apply wt_every sym m oe (wt_forget r) q d fe split
  intro a ra
  rcases r a ra with eq|⟨H,J,x,y,p,h,xy,k,u,v,eu,xv,uv⟩
  · exact .inl eq
  exact .inr ⟨H,J,p,⟨e,x,u,v,eu,xv,h,uv⟩,(sgl_witness p h xy k).1⟩

end

/-! ## ReturnSingleReduced -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d i k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {V : X → X → Prop}

theorem sgl_weak (fr : sgl_frame Q e o M) : still_weak Q e o M := by
  obtain ⟨sym,m,oe,r,f,D,q,d,fe,_,split⟩ := fr
  obtain ⟨step,loc,proj,_⟩ := sgl_local sym m oe q r split
  have nf : ¬ Origin Q f := fun z => pmx_live sym step ((d.origin fe).mp z)
  refine ⟨sym,step,f,D,q,pmv_turn_of d fe,sgl_distinct sym (ge_off sym nf q) r,?_⟩
  intro x u xu xe
  obtain ⟨a,V,v,xa,ea⟩ := loc x xe
  refine ⟨a,V,pmv_turn_of v xa,ea,?_⟩
  intro fu y w yw ye fw
  have row := proj _ _ _ _ xu yw xe ye fu fw
  obtain ⟨b,yb⟩ := v.left y
  obtain ⟨i,ri,ia⟩ := ea
  have ab := (ir_push_row v xa yb).mp row
  exact ⟨b,pmv_turn_of v yb,i,ri,fun k => (ia k).trans (ab k)⟩

theorem sgl_exact : sgl_frame Q e o M ↔ ent_frame Q e o M :=
  ⟨fun fr => sgl_upgrade fr (still_weak_impossible (sgl_weak fr)),sgl_forward⟩

def sgl_datum (Q : X → X → Prop) :=
  ∃ e o M, sgl_frame Q e o M ∧ ∀ D, pmv_pair Q D D → sgl_row Q e D

theorem sgl_iff : sgl_datum Q ↔ ent_datum Q :=
  ⟨fun ⟨e,o,M,f,t⟩ => ⟨e,o,M,sgl_exact.mp f,t⟩,
    fun ⟨e,o,M,f,t⟩ => ⟨e,o,M,sgl_exact.mpr f,t⟩⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation
open AreaLaw

/-! ## NativeWholeExchange -/
section
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i j x y o r s u v l m : X}

theorem probe_exchange (p : Spine Q e f o) :
    ∃ D, ProbeSymmetry Q D ∧ D e f ∧ D f e := by
  obtain ⟨D,m,ef,fe,fix⟩ := p.exchange
  refine ⟨D,⟨m.left,m.right,?_⟩,ef,fe⟩
  intro x y u v xu yv
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  have gu := p.exchange_grid m ef fe fix gx xu
  have gv := p.exchange_grid m ef fe fix gy yv
  obtain ⟨_,i⟩ := adjoint_exists p gy.1
  obtain ⟨_,j⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,l⟩ := p.product gx.1 i.1
  obtain ⟨_,r⟩ := p.product gx.2.1 j.1
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,s⟩ := ops.sum_exists p.origin (product_axis l) (product_axis r)
  exact (probe_equal p (pair_grid p gx gy i j l r s)
    (pair_grid p gu gv j i r l (ops.commute p.origin s))).mpr rfl

end

/-! ## NativeWholeProbes -/
section
variable {X : Type} {Q : X → X → Prop}
variable {g k x y r s u v d : X}
variable {D : X → X → Prop}

theorem probe_bridge (d : ProbeSymmetry Q D) : Bridge Q Q D := by
  refine ⟨d.1,d.2.1,?_⟩
  intro x y u v r s
  have k := d.2.2 r s Eq (identity_dilation Q)
  constructor
  · intro edge
    obtain ⟨_,rfl,g⟩ := k.mp ⟨_,rfl,edge⟩
    exact g
  intro edge
  obtain ⟨_,rfl,g⟩ := k.mpr ⟨_,rfl,edge⟩
  exact g

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## ReturnPureMotion -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Origin Radial Plus)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open NativeIncidencePlane (Same)
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {s n g : X}
variable {r : X}
variable {Y : Type}
variable {J : Y}
variable {Z : Type}
variable {H : Y → Z → Prop}

/-- Extend an ordered orthonormal pair to a change of axes. -/
theorem pure_change (s : Start Q e f o) (uu : Projective.pairing Q e u u e)
    (vv : Projective.pairing Q e v v e) (uv : Projective.pairing Q e u v o) :
    Transport (Projective.pairing Q e) (ReadAxes Q e f u v) := by
  have p := s.1.spine
  have a := s.from_contact
  obtain ⟨_,b,db,ub,rb⟩ := p.orbits.transitive u
  obtain ⟨_,z,_,_,eb,_⟩ := phase p a (cx_ab s) rb
    (axial_normal p rb (normal_image db ub (ix_normal s uu)))
  have d := compose_bridge z db.flip

  obtain ⟨_,jv⟩ := d.right v
  have n := normal_image d.flip jv (ix_normal s vv)
  have silent := (Reproduction.silent_iff p (normal_live p (ix_normal s uu))).mpr
    (square_zero_flip p uv)
  have perp : Same Q u o v := fun t r => ⟨fun g => (p.origin _ g).elim,fun g => (silent t r g).elim⟩
  have keep : PreservesProbes Q (Projective.pairing Q e) := by
    intro x y i j b z
    obtain ⟨_,_,l,_⟩ := pair_value p x y
    obtain ⟨_,_,r,_⟩ := pair_value p i j
    obtain rfl := (probe_equal p l r).mp b
    exact ⟨fun k => pair_unique p l k ▸ r,fun k => pair_unique p r k ▸ l⟩
  obtain ⟨_,m,ee,fj⟩ := second_action p a keep n
    (d.flip.same ⟨b,eb,ub⟩ (p.bridge_pin d.flip) jv perp)
  have g := compose_bridge (ix_pair_bridge s m) d
  exact ⟨axes_total p u v,axes_onto p g ⟨_,ee,b,eb,ub⟩ ⟨_,fj,jv⟩ a,
    fun k w => axes_pair p a g ⟨_,ee,b,eb,ub⟩ ⟨_,fj,jv⟩ k w⟩

/-- The transverse mark has no contacts on the reference axis. -/
theorem pure_quiet (p : Spine Q e f o) : sx_quiet Q e f :=
  fun _ r h => p.origin _ ((p.high _ r).mpr h)

/-- A forward incidence condition already reflects incidence. -/
theorem pure_reflect (p : Spine Q e f o) (ax : pj_axis Q e o)
    (m : pmv_pair Q M N) : sc_pair Q M N :=
  pmv_reflect (fun _ _ => p.symmetric)
    (fun a r => (ax a r).imp id (fun ⟨⟨u,v,d,b⟩,_⟩ => ⟨u,v,pmv_of d,b⟩))
    (ge_off (fun _ _ => p.symmetric) p.upright (pure_quiet p)) m

theorem pure_row_of_turn (p : Spine Q e f o) (ax : pj_axis Q e o)
    (d : sc_turn Q D) : sgl_row Q e D := by
  intro x u v eu xv H J m
  have r := d.2.2 xv eu H J (pure_reflect p ax m)
  constructor
  · rintro ⟨a,ea,k⟩
    obtain ⟨b,ub,l⟩ := r.mp ⟨a,ea,p.symmetric k⟩
    exact ⟨b,ub,p.symmetric l⟩
  rintro ⟨b,ub,l⟩
  obtain ⟨a,ea,k⟩ := r.mpr ⟨b,ub,p.symmetric l⟩
  exact ⟨a,ea,p.symmetric k⟩

/-- Use the same origin-fixing translations and paired motions as in
    the incidence chart. Commutation of all scalar products forces
    simultaneous actions to preserve every probe, at every pair. -/
theorem pure_simultaneous (s : Start Q e f o) (d : sc_pair Q D D) : sc_turn Q D := by
  have p := s.1.spine
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  refine ⟨d.1.1,d.1.2.1,?_⟩
  intro x y u v xu yv M N m
  obtain ⟨b,yb⟩ := m.1.1 y
  obtain ⟨c,vc⟩ := m.1.1 v
  obtain ⟨a,ba⟩ := d.1.1 b
  have row := s.2.1 o p.origin D M (sc_parallel p d) (sc_parallel p m)
    (sc_fixed p d) (sc_fixed p m) y v b a c yv yb ba vc
  have ac : Q u a ↔ Q u c :=
    ⟨fun h => p.symmetric ((row u).mp (p.symmetric h)),
     fun h => p.symmetric ((row u).mpr (p.symmetric h))⟩
  exact (rb_hit sym m yb x).trans ((d.2.2 xu ba).trans (ac.trans (rb_hit sym m vc u).symm))

theorem pure_exchange (p : Spine Q e f o) (ax : pj_axis Q e o) :
    ∃ D, Bridge Q Q D ∧ D f e ∧ sgl_row Q e D := by
  obtain ⟨_,d,_,fe⟩ := probe_exchange p
  exact ⟨_,probe_bridge d,fe,pure_row_of_turn p ax
    (sc_turn_of (fun _ _ => p.symmetric) (sx_graph (fun _ _ => p.symmetric) p.origin p.unit) d)⟩

theorem pure_normalize (h : cor_roots Q e f) (s : Start Q e f o)
    (nx : ¬ Origin Q x) :
    ∃ y t, (idc_core Q e f o x → idc_core Q e f o y) ∧ Projective.pairing Q e y y e ∧
      ProjectiveScale Q e t x y ∧ ¬ Origin Q t := by
  have p := s.1.spine
  have cl := idc_closed Q e f o
  obtain ⟨a,ra,xx,_⟩ := pair_value p x x
  have na : ¬ Origin Q a := fun w => nx (diagonal_null p (p.pin w ▸ xx))
  obtain ⟨r,sr,rr⟩ := cor_sqrt h s (diagonal_square p s.from_contact xx)
  have ar := norm_square_fixed p sr
  have nr := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr rr) na).1
  obtain ⟨t,rt,nt,inv,rev,_⟩ := p.two_sided_inverse ar.1 nr
  obtain ⟨y,w⟩ := scale_full p rt x
  have ty (u : idc_core Q e f o x) := cl.2.2.2.2.1 (cl.2.2.2.2.2.1 (ix_pair s u u xx) rr) inv
  have yx := scale_pairing_left p w xx (p.inverse_undo rev rr)
  obtain ⟨_,_,xy,_⟩ := pair_value p x y
  have eq := adjoint_unique p (pair_hermitian p yx xy) ar
  exact ⟨y,t,fun u => ix_scale s (ty u) u w,scale_pairing_left p w (eq ▸ xy) rev,w,nt⟩

/-- The conjugate quarter-turn is a second generated unit vector. -/
theorem pure_mate (s : Start Q e f o)
    (xx : Projective.pairing Q e x x e) :
    ∃ y, (idc_core Q e f o x → idc_core Q e f o y) ∧ Projective.pairing Q e y y e ∧ Projective.pairing Q e x y o := by
  have p := s.1.spine
  have l := Seed.moves p.incidence p.moves
  have cl := idc_closed Q e f o
  obtain ⟨a,b,g⟩ := p.cover x
  obtain ⟨c,ac⟩ := adjoint_exists p g.1
  obtain ⟨d,bd⟩ := adjoint_exists p g.2.1
  obtain ⟨k,dk⟩ := l.solve p.origin bd.1 (zero_axis p.origin)
  have rk := ((p.incidence.projective_plus p.moves _ _ _).mpr dk).2.1
  obtain ⟨j,kj⟩ := adjoint_exists p rk
  obtain ⟨_,zero,bj⟩ := (bd.reverse p).negative p kj ⟨_,p.origin,dk⟩
  have neg : Plus Q e f b j o := p.pin zero ▸ bj
  obtain ⟨y,w⟩ := p.incidence.make p.moves rk ac.1
  obtain ⟨_,aa⟩ := p.product g.1 ac.1
  obtain ⟨_,bb⟩ := p.product g.2.1 bd.1
  obtain ⟨_,sum⟩ := l.sum_exists p.origin (product_axis aa) (product_axis bb)
  have eq := pair_unique p (pair_grid p g g ac bd aa bb sum) xx
  have yy := pair_grid p w w kj (ac.reverse p) (cx_negative_mul p dk neg (cx_ab s bb))
    (cx_ab s aa) (l.commute p.origin sum)
  obtain ⟨_,ab⟩ := p.product g.1 g.2.1
  obtain ⟨_,aj⟩ := p.product g.1 kj.1
  exact ⟨y,fun u => cl.2.2.2.2.2.2 (cl.2.2.1 (ix_adjoint s (ix_coords s u g).2 bd) dk)
    (ix_adjoint s (ix_coords s u g).1 ac) w,
    eq ▸ yy,pair_grid p g w kj (ac.reverse p) aj (cx_ab s ab)
      (l.commute p.origin (p.left_dist neg ab aj (p.times_zero_right g.1)))⟩

/-- Move a point to the line by an exact transport of the recovered
    pairing. When the point is generated, the motion restricts in both
    directions to the generated part. -/
theorem pure_transport (h : cor_roots Q e f) (s : Start Q e f o) (x : X) :
    ∃ D y, Transport (Projective.pairing Q e) D ∧ D x y ∧ Radial Q e y ∧
      (idc_core Q e f o x → ∀ {a b}, D a b → (idc_core Q e f o a ↔ idc_core Q e f o b)) := by
  have p := s.1.spine
  obtain ⟨_,_,g,i,r⟩ := p.orbits.transitive x
  rcases p.split r with z|k
  · have eq := p.pin ((g.origin i).mpr z)
    have tr : Transport (Projective.pairing Q e) Eq :=
      ⟨fun x => ⟨x,rfl⟩,fun y => ⟨y,rfl⟩,fun l r _ => l ▸ r ▸ Iff.rfl⟩
    exact ⟨_,_,tr,rfl,eq.symm ▸ zero_axis p.origin,fun _ {_ _} t => t ▸ Iff.rfl⟩
  obtain ⟨a,t,ua,aa,w,nt⟩ := pure_normalize h s (fun z => k ((g.origin i).mp z))
  obtain ⟨b,ub,bb,ab⟩ := pure_mate s aa
  have change := pure_change s aa bb ab
  obtain ⟨_,ra,xa,_⟩ := pair_value p x a
  obtain ⟨_,rb,xb,_⟩ := pair_value p x b
  obtain ⟨_,m⟩ := p.product w.1 rb
  have eq := pair_unique p (scale_pairing_left p w xb m) ab
  have zero := PencilMoves.cancel_factor p.incidence.rays nt (eq ▸ m) (p.times_zero_right w.1)
  exact ⟨_,_,change,⟨_,_,xa,zero ▸ xb,p.row_zero ra⟩,ra,
    fun u {_ _} l => ix_invariant s (ua u) (ub (ua u)) change l⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## Datum -/
namespace Concise.ContactInput

def datum {X : Type} (Q : X → X → Prop) : Prop :=
  let axis (x y : X) := x=y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let same (k x y : X) := ∀ w, axis k w → (Q x w ↔ Q y w)
  let aligned (k y : X) := ∃ z, axis k z ∧ ∀ w, Q z w ↔ Q y w
  let quiet (k x : X) := ∀ t, axis k t → ¬ Q x t
  let motion (T : X → X → Prop) :=
    (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧
    ∀ {x y}, T x y → ∀ k, aligned k x ↔ aligned k y
  let pair (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {x y u v}, H x u → J y v → Q x y → Q u v
  let hit (H : X → X → Prop) (x y : X) := ∃ z, H x z ∧ Q z y
  let equal (x y u v : X) := ∀ H J, pair H J → (hit H x y ↔ hit H u v)
  let turn (D : X → X → Prop) :=
    (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
    ∀ {x y u v}, D x u → D y v → (Q x y ↔ Q u v)
  let shift (M : X → X → Prop) :=
    (∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧
    ∀ {k x y u v}, ¬ (∀ w, ¬ Q k w) → M x u → M y v → same k x y → same k u v
  let returns (e : X) (D : X → X → Prop) :=
    ∀ x u v, D e u → D x v → equal e x u v
  let frame (e o : X) (M : X → X → Prop) :=
    (∀ x y, Q x y → Q y x) ∧ shift M ∧ M o e ∧
    (∀ a, axis e a → a=o ∨ ∃ H J x y, pair H J ∧ hit H e x ∧ J x y ∧
      ∀ z, aligned e z → Q z y → z=a) ∧
    ∃ f D, quiet e f ∧ turn D ∧ D f e ∧ returns e D ∧
      ∀ x u, M x u → (∃ t, axis e t ∧ Q u t) ∨ Q x e ∧
        ((axis e x ∧ equal e e x x) ∨
          ∃ t a V, axis f t ∧ Q u t ∧ turn V ∧ V x a ∧ axis e a)
  ∃ e o M, frame e o M ∧ ∀ D, pair D D → returns e D

end Concise.ContactInput

namespace Concise.ContactInput

def phase {X : Type} (Q : X → X → Prop) : Prop :=
  let axis (x y : X) := x=y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let same (k x y : X) := ∀ w, axis k w → (Q x w ↔ Q y w)
  let aligned (k y : X) := ∃ z, axis k z ∧ row z y
  let motion (T : X → X → Prop) :=
    (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧ ∀ {x y}, T x y → ∀ k, aligned k x ↔ aligned k y
  let pair (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {x y u v}, H x u → J y v → Q x y → Q u v
  let turn (D : X → X → Prop) :=
    (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧ ∀ {x y u v}, D x u → D y v → (Q x y ↔ Q u v)
  let seen (B : X → X → Prop) (x u : X) := ∀ t, B x t ↔ Q u t
  let twice (A : X → X → Prop) (x y : X) := ∃ z, A x z ∧ A z y
  ∃ e o B f D, (∀ x y, Q x y → Q y x) ∧
    ((∀ x, ∃ u, seen B x u) ∧ (∀ u, ∃ x, seen B x u) ∧
      ∀ {k x y t}, axis k t → same k x y → B x t → B y t) ∧ seen B o e ∧
    (∀ t, axis e t → ¬ Q f t) ∧ turn D ∧ D f e ∧
    (∀ x, (∃ t, axis e t ∧ B x t) ∨ Q x e ∧
      (axis e x ∨ ∃ t a V, axis f t ∧ B x t ∧ turn V ∧ V x a ∧ axis e a)) ∧
    ∃ P, (∀ x y t, aligned e x → aligned e y → Q x t → Q y t → x=y) ∧
      (∃ T i j, pair P T ∧ P e i ∧ T j e ∧ i≠j) ∧
      ∀ a, axis e a → a=o ∨
        ∃ H J i u v, pair H J ∧ H e i ∧ H i a ∧ D e u ∧ D i v ∧ H u v ∧
          (Q a e → twice H a e) ∧
          ∃ b c d z, twice J b e ∧ P b c ∧ twice H c z ∧ twice J d a ∧ P d z

end Concise.ContactInput

namespace Concise.ContactInput

def squares {X : Type} (Q : X → X → Prop) : Prop :=
  let axis (x y : X) := x=y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let same (k x y : X) := ∀ w, axis k w → (Q x w ↔ Q y w)
  let aligned (k y : X) := ∃ z, axis k z ∧ row z y
  let motion (T : X → X → Prop) :=
    (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧ ∀ {x y}, T x y → ∀ k, aligned k x ↔ aligned k y
  let pair (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {x y u v}, H x u → J y v → Q x y → Q u v
  let turn (D : X → X → Prop) :=
    (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧ ∀ {x y u v}, D x u → D y v → (Q x y ↔ Q u v)
  let shift (M : X → X → Prop) :=
    (∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧ ∀ {k x y u v}, ¬ (∀ w, ¬ Q k w) →
      M x u → M y v → same k x y → same k u v
  ∃ e o M f D, (∀ x y, Q x y → Q y x) ∧ shift M ∧ M o e ∧
    (∀ t, axis e t → ¬ Q f t) ∧ turn D ∧ D f e ∧
    (∀ x u, M x u → (∃ t, axis e t ∧ Q u t) ∨ Q x e ∧
      (axis e x ∨ ∃ t a V, axis f t ∧ Q u t ∧ turn V ∧ V x a ∧ axis e a)) ∧
    (∀ {x y}, axis e x → row y x → y=x) ∧
    ∀ a, axis e a → a=o ∨
      ∃ H J i u v, pair H J ∧ H e i ∧ H i a ∧
        D e u ∧ D i v ∧ H u v ∧
        (M a o → ∃ j, H a j ∧ H j e) ∧
        ∀ b, axis e b → b=o ∨
          ∃ P T c, pair P T ∧ P e b ∧ P i c ∧ H b c

end Concise.ContactInput

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw

/-! ## ReturnSingleLiteral -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d i j l m x u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {V : X → X → Prop}

/-- Unpack the two uses of a comparison-preserving total relation.
All other phrases in the standalone statement agree by reduction. -/
theorem sgl_literal : Concise.ContactInput.datum Q ↔ sgl_datum Q := by
  constructor
  · rintro ⟨e,o,M,⟨sym,m,oe,r,f,D,q,⟨l,n,d⟩,fe,row,test⟩,all⟩
    refine ⟨e,o,M,⟨sym,m,oe,r,f,D,q,⟨l,n,d⟩,fe,row,?_⟩,all⟩
    intro x u xu
    rcases test x u xu with t|⟨xe,c|⟨t,a,V,rt,ut,⟨i,j,p⟩,xa,ra⟩⟩
    · exact .inl t
    · exact .inr ⟨xe,.inl c⟩
    exact .inr ⟨xe,.inr ⟨t,a,V,rt,ut,⟨i,j,p⟩,xa,ra⟩⟩
  rintro ⟨e,o,M,⟨sym,m,oe,r,f,D,q,d,fe,row,test⟩,all⟩
  refine ⟨e,o,M,⟨sym,m,oe,r,f,D,q,⟨d.left,d.right,fun a b => d.edge a b⟩,fe,row,?_⟩,all⟩
  intro x u xu
  rcases test x u xu with t|⟨xe,c|⟨t,a,V,rt,ut,v,xa,ra⟩⟩
  · exact .inl t
  · exact .inr ⟨xe,.inl c⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,rt,ut,⟨v.left,v.right,fun a b => v.edge a b⟩,xa,ra⟩⟩

end

/-! ## ReturnPureLaw -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d i l m x y w u v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {s n : X}
variable {r : X}

/-- With the source fixed, the extra one-contact frame condition
    is precisely the existence of the signed roots. -/
theorem pure_frame (s : Start Q e f o) : cor_roots Q e f ↔ sgl_frame Q e o (IntrinsicSum Q e) := by
  have p := s.1.spine
  have ax := pure_axis s
  refine ⟨?_, fun b => (pure_axis_iff s).mp b.2.2.2.1⟩
  intro roots
  have m := sc_translate p e
  obtain ⟨_,d,fe,w⟩ := pure_exchange p ax
  exact ⟨fun _ _ => p.symmetric,⟨m.total,m.onto,fun n u v => (m.compare n u v).mp⟩,
    ((sum_laws p).reversible.zero p.origin e).2,
    pure_sgl_axis s roots,f,_,pure_quiet p,d,fe,w,pure_step s⟩

theorem pure_datum (s : Start Q e f o) (r : cor_roots Q e f) : Concise.ContactInput.datum Q :=
  sgl_literal.mpr ⟨e,o,_,(pure_frame s).mp r,
    fun _ m => pure_row_of_turn s.1.spine (pure_axis s)
      (pure_simultaneous s (pure_axis_reflect s m))⟩

theorem pure_shift (s : Start Q e f o) : sc_shift Q e o := by
  have p := s.1.spine
  obtain ⟨c,a,zero,_,neg,ae⟩ := s.from_contact
  obtain rfl := p.pin zero
  have unit := (sum_laws p).reversible.zero p.origin
  refine ⟨_,a,sc_translate p e,PolarSpectral.polar_spectral_swap p neg,ae,(unit e).2,?_⟩
  intro x
  obtain ⟨y,xy⟩ := (sc_translate p e).total x
  exact ⟨_,_,sc_translate p x,(unit x).2,PolarSpectral.polar_spectral_swap p xy,xy⟩

theorem pure_base (s : Start Q e f o) (r : cor_roots Q e f) : sc_base Q e o := by
  have p := s.1.spine
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  refine ⟨sym,p.thin,p.origin,pure_shift s,?_,pure_test s⟩
  intro x
  obtain ⟨_,_,d,l,ry,_⟩ := pure_transport r s x
  exact ⟨_,_,sc_turn_of sym (sx_graph sym p.origin p.unit)
    ((probe_symmetry_iff p).mpr d),l,(p.aligned_axis _).mpr ry⟩

theorem pure_law (s : Start Q e f o) (r : cor_roots Q e f) : rf_law Q e o := by
  have p := s.1.spine
  have u := (ev_unit_iff p).mpr (cx_ab s)
  have i : ev_input Q e o := ⟨pure_base s r,pure_axis s,ev_cover_of p,u⟩
  obtain ⟨b,cal⟩ := u
  exact ⟨i.1,i.2.1,b,rf_any i ((ev_square_iff p (cx_ab s)).mpr r) cal⟩

end

/-! ## ReturnPureSolution -/
section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e o a b c d h i j k l m x u : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}
variable {L : X → X → X → Prop}
variable {s : X}
variable {A : X → X → X → X → Prop} {r : X}
variable {Y : Type} {R : Y → Y → Prop}
variable {E F O : Y}
variable {Z : Type}
variable {G : X → Z → Prop}

/-- Pull back the readings on a single chart. Once the chart and unit
    are fixed, every exact action gives both of these same readings. -/
theorem pure_marked (h : Concise.ContactInput.datum Q) (fr : sgl_frame Q e o M) :
    ∃ (K L : X → X → X → Prop) (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      rf_solution Q e K L ∧ Start R E F O ∧ cor_roots R E F ∧
      G e E ∧ G o O ∧ (∀ {x a b}, G x a → G x b → a=b) ∧
      (Bridge Q R G ∨ Bridge Q (po_flip R O) G) ∧ rf_exact R (Deflect R E) ∧
      ∀ A, rf_exact R A → ir_carry G K (rf_value R A E) ∧ ir_carry G L (rf_partner R A E) := by
  obtain ⟨Y,R,G,E,F,O,s,r,dist,de,dz,single,side⟩ :=
    pure_lift_chart (sgl_exact.mp fr) (sgl_iff.mp (sgl_literal.mp h))
  obtain ⟨K,k⟩ := pure_lift_table (G := G) single (rf_value R (Deflect R E) E)
  obtain ⟨L,l⟩ := pure_lift_table (G := G) single (rf_partner R (Deflect R E) E)
  have a := pure_exact s
  have sol : rf_solution Q e K L := by
    refine ⟨dist,Y,R,G,E,O,_,side.imp id ?_,de,pure_law s r,a,k,l⟩
    exact fun d => ⟨d.left,d.right,fun b c =>
      (d.edge b c).trans (pure_lift_cycle s a _ _)⟩
  refine ⟨K,L,Y,R,G,E,F,O,sol,s,r,de,dz,@single,side,a,?_⟩
  intro A exactA
  have u := pure_act_agrees s exactA
  exact ⟨fun i j m => (k i j m).trans (u.1 _ _ _).symm,
         fun i j m => (l i j m).trans (u.2 _ _ _).symm⟩

end

/-! ## ReturnPureBack -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {L : X → X → X → Prop}
variable {s : X}
variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E F O : Y}
variable {A : Y → Y → Y → Y → Prop}
variable {B : Y}

theorem pure_back_axis (d : Bridge Q R G) (de : G e E) (dz : G o O)
    (dist : DistinctAxis R E) (fr : sgl_frame Q e o M) : sgl_axis R E O := by
  have upgrade := (cpx_pairs (ent_marked.mp (sgl_exact.mp fr)).1).1
  intro b rb
  obtain ⟨a,da,_,ra⟩ := d.flip.ray de rb
  rcases fr.2.2.2.1 a ra with eq|⟨H,J,x,y,m,⟨i,ei,ix⟩,xy,pin⟩
  · subst a
    exact .inl (dist rb (d.same_row dz da)).symm
  obtain ⟨X',dx⟩ := d.left x
  obtain ⟨Y',dy⟩ := d.left y
  obtain ⟨I',di⟩ := d.left i
  refine .inr ⟨_,_,X',Y',pmv_of (ir_pair d (upgrade H J m)),
    ⟨I',⟨e,i,de,di,ei⟩,(d.edge di dx).mp ix⟩,⟨x,y,dx,dy,xy⟩,?_⟩
  intro w l h
  obtain ⟨z,dz'⟩ := d.right w
  obtain rfl := pin z ((ir_aligned d de dz').mpr l) ((d.edge dz' dy).mpr h)
  exact dist rb (d.same_row dz' da)

theorem pure_back_step (d : Bridge Q R G) (de : G e E) (df : G f F)
    (up : ∀ A B, pmv_pair R A B → sc_pair R A B)
    (step : sgl_step Q e f M) (dist : DistinctAxis R E) :
    sgl_step R E F (ir_push G M) := by
  rintro a b ⟨x,u,dx,du,xu⟩
  rcases step x u xu with ⟨t,rt,ut⟩|⟨xe,⟨rx,h⟩|⟨t,k,V,rt,ut,v,xk,rk⟩⟩
  · obtain ⟨T',dt,_,r⟩ := d.ray de rt
    exact .inl ⟨T',r,(d.edge du dt).mp ut⟩
  · exact .inr ⟨(d.edge dx de).mp xe,.inl ⟨ir_carry_push_radial dist d de dx rx,
      ent_push_same d de de dx dx up h⟩⟩
  obtain ⟨T',dt,_,r⟩ := d.ray df rt
  obtain ⟨K',dk,_,s⟩ := d.ray de rk
  exact .inr ⟨(d.edge dx de).mp xe,.inr ⟨T',K',_,r,(d.edge du dt).mp ut,
    across_bridge d v,⟨_,_,dx,xk,dk⟩,s⟩⟩

/-- Aliases away from the marked axis do not affect the datum. -/
theorem pure_back_transport (d : Bridge Q R G) (de : G e E) (dz : G o O)
    (dist : DistinctAxis R E) (fr : sgl_frame Q e o M)
    (ok : Concise.ContactInput.datum Q) :
    ∃ N, sgl_frame R E O N ∧ ∀ D, pmv_pair R D D → sgl_row R E D := by
  have axis := pure_back_axis d de dz dist fr
  have base := (ent_marked.mp (sgl_exact.mp fr)).1
  have sym := ir_push_sym d fr.1
  have sum := ir_parallel d base.2.1.1
  obtain ⟨_,_,oe,_,f,D,q,b,fe,row,step⟩ := fr
  obtain ⟨F,df⟩ := d.left f
  have quiet := ir_quiet d de df q
  have nf : ¬ Origin R F := fun z =>
    ex_live_e base.1 base.2.1 ((b.origin fe).mp ((d.origin df).mpr z))
  have up : ∀ A B, pmv_pair R A B → sc_pair R A B :=
    fun _ _ => pmv_reflect sym (sgl_reach axis) (ge_off sym nf quiet)
  refine ⟨_,⟨sym,pmx_of sum,⟨o,e,dz,de,oe⟩,axis,F,_,quiet,across_bridge d b,⟨f,e,df,fe,de⟩,
    ?_,pure_back_step d de df up step dist⟩,?_⟩
  · rintro a u v ⟨x,y,dx,xy,dy⟩ ⟨z,w,dz',zw,dw⟩
    obtain ⟨_,ne,ax,_⟩ := ent_facts base
    have pin := ((ax e (.inl rfl)).resolve_left ne).2
    have eq := pin x (d.flip.same_row de dx)
    subst x
    exact ent_push_same d de dz' dy dw up (row z y w xy zw)
  intro H h a u v eu av
  obtain ⟨x,dx⟩ := d.right a
  obtain ⟨y,dy⟩ := d.right u
  obtain ⟨z,dz'⟩ := d.right v
  have pair := ir_pair d.flip (up _ _ h)
  have ok' := sgl_iff.mp (sgl_literal.mp ok)
  exact ent_push_same d de dx dy dz' up (ent_all ok' (pmv_of pair)
    ⟨E,u,de,dy,eu⟩ ⟨a,v,dx,dz',av⟩)

theorem pure_back_frames : sgl_frame Q e o M ↔ cf_frame Q e o M :=
  sgl_exact.trans (ent_marked.trans (cpx_marked.trans oc_marked))

theorem pure_back_criterion : Concise.ContactInput.datum Q ↔ cf_datum Q :=
  sgl_literal.trans (sgl_iff.trans (ent_iff.trans
    (pmx_exact.trans (rdr_exact.trans oc_exact))))

/-- The marked chart has no loops. Its opposite keeps the simultaneous
    comparisons, with the displacement changed by intrinsic negation. -/
theorem pure_back_flip (st : Start Q e f o) (fr : sgl_frame Q e o M)
    (ok : Concise.ContactInput.datum Q) :
    sgl_frame (po_flip Q o) e o (Chain (po_neg Q o) M) ∧
    Concise.ContactInput.datum (po_flip Q o) := by
  have h := pure_back_frames.mp fr
  have seed := (cf_unmarked h).2.2.2
  have opp := cf_opposite seed
  have base := (cf_cases h).resolve_right (fun k => clean st.1.spine st.from_contact e k.1)
  have rev := cf_other base (fun _ _ => Iff.rfl) (cf_sym seed opp)
  refine ⟨pure_back_frames.mpr rev,pure_back_criterion.mpr ⟨?_,e,o,_,rev⟩⟩
  intro H J a b
  exact (uc_common opp.1).mp ((pure_back_criterion.mp ok).1 H J
    ((cf_pairs seed opp).mp a) ((cf_pairs seed opp).mp b))

/-- Recover the literal condition on the original carrier. Every chart
    and every choice of polarity allowed by the response law is covered. -/
theorem pure_back (sol : rf_solution Q e K L) :
    ∃ o M, sgl_frame Q e o M ∧ ∀ D, pmv_pair Q D D → sgl_row Q e D := by
  obtain ⟨dist,Y,R,G,E,O,A,side,de,law,exactA,_,_⟩ := sol
  obtain ⟨F,st⟩ := ev_forward (rf_forward law).1
  have fr := (pure_frame st).mp (cor_full law st)
  have ok := pure_datum st (cor_full law st)
  rcases side with d|d
  · obtain ⟨o,dz⟩ := d.right O
    exact ⟨o,pure_back_transport d.flip de dz dist fr ok⟩
  obtain ⟨o,dz⟩ := d.right O
  have rev : Bridge Q (po_flip R O) G :=
    ⟨d.left,d.right,fun x y => (d.edge x y).trans (pure_lift_cycle st exactA _ _).symm⟩
  obtain ⟨b,c⟩ := pure_back_flip st fr ok
  exact ⟨o,pure_back_transport rev.flip de dz dist b c⟩

/-- The displacement and the auxiliary axis can change. The mark e is
    identical in the premise and the conclusion in both directions. -/
theorem pure_pointed_iff :
    (∃ o M, sgl_frame Q e o M ∧ ∀ D, pmv_pair Q D D → sgl_row Q e D) ↔
    ∃ K L, rf_solution Q e K L := by
  constructor
  · rintro ⟨o,M,fr,all⟩
    obtain ⟨K,L,_,_,_,_,_,_,sol,_⟩ :=
      pure_marked (sgl_literal.mpr ⟨e,o,M,fr,all⟩) fr
    exact ⟨K,L,sol⟩
  rintro ⟨K,L,sol⟩
  exact pure_back sol

end

/-! ## ReturnBareWitness -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a i x y z : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {H J M : X → X → Prop}

/-- A single positive contact already isolates the reached row.
    This statement allows all multiplicities of point names. -/
theorem wa_row (p : pmv_pair Q H J) (ei : H e i) (ia : H i a) (ix : Q i x) :
    ∃ y, J x y ∧ Q a y ∧ ∀ z, Aligned Q e z → Q z y → SameRow Q z a := by
  obtain ⟨y,xy⟩ := p.2.1.1 x
  have ay := p.2.2 ia xy ix
  refine ⟨y,xy,ay,?_⟩
  intro z ez zy
  have zi := (p.1.2.2 ei z).mp (total_aligned_flip ez)
  exact ge_touch ((p.1.2.2 ia z).mp zi) zy ay

theorem wa_positive (distinct : DistinctAxis Q e) (ra : Radial Q e a)
    (p : pmv_pair Q H J) (ei : H e i) (ia : H i a) (ix : Q i x) :
    ∃ y, J x y ∧ ∀ z, Aligned Q e z → Q z y → z=a := by
  obtain ⟨y,xy,_,row⟩ := wa_row p ei ia ix
  exact ⟨y,xy,fun z ez zy => distinct ra (row z ez zy)⟩

/-- The old isolation condition places the target precisely on the
    second application of the very motion that produced the hit. -/
theorem wa_reach (p : pmv_pair Q H J) (hit : Chain H Q e x)
    (xy : J x y) (pin : ∀ z, Aligned Q e z → Q z y → z=a) :
    ∃ i, H e i ∧ H i a ∧ Q i x := by
  obtain ⟨i,ei,ix⟩ := hit
  obtain ⟨z,iz⟩ := p.1.1 i
  have za := pin z ((p.1.2.2 iz e).mp (p.1.aligned ei)) (p.2.2 iz xy ix)
  exact ⟨i,ei,za ▸ iz,ix⟩

theorem wa_distinct (fr : sgl_frame Q e o M) : DistinctAxis Q e := by
  have seed := (cf_unmarked (pure_back_frames.mp fr)).2.2.2
  have z := (cf_empty seed).1
  intro x y r row
  exact rs_names z (ex_live_e seed.1 seed.2.1) seed.2.2.1 r row

end

/-! ## ReturnBareAxis -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {H J M : X → X → Prop}

/-- The first motion takes two steps to the target. Its first step and
    the transverse turn have a common endpoint in either order. -/
def wa_square (Q : X → X → Prop) (e a : X) (D H : X → X → Prop) :=
  ∃ J i u b, pmv_pair Q H J ∧ H e i ∧ H i a ∧ D e u ∧ D i b ∧ H u b

def wa_axis (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  DistinctAxis Q e ∧ ∀ a, Radial Q e a → a=o ∨ ∃ H, wa_square Q e a D H

/-- Allow all names of the very same output row. -/
theorem wa_saturate (p : pmv_pair Q H J) : pmv_pair Q (Chain H (SameRow Q)) J := by
  refine ⟨⟨?_,?_,?_⟩,p.2.1,?_⟩
  · intro x
    obtain ⟨y,xy⟩ := p.1.1 x
    exact ⟨y,y,xy,fun _ => Iff.rfl⟩
  · intro y
    obtain ⟨x,xy⟩ := p.1.2.1 y
    exact ⟨x,y,xy,fun _ => Iff.rfl⟩
  · rintro x y ⟨z,xz,r⟩ k
    apply (p.1.2.2 xz k).trans
    exact ⟨fun ⟨i,ri,h⟩ => ⟨i,ri,fun t => (h t).trans (r t)⟩,
      fun ⟨i,ri,h⟩ => ⟨i,ri,fun t => (h t).trans (r t).symm⟩⟩
  rintro x y u v ⟨z,xz,r⟩ yv xy
  exact (r v).mp (p.2.2 xz yv xy)

theorem wa_square_of (d : Bridge Q Q D) (p : pmv_pair Q H J)
    (ei : H e i) (ia : H i a) (ix : Q i x)
    (eu : D e u) (xv : D x v) (hit : Chain H Q u v) :
    wa_square Q e a D (Chain H (SameRow Q)) := by
  obtain ⟨b,ib⟩ := d.left i
  obtain ⟨t,ut,tv⟩ := hit
  have ub := (ir_aligned d eu ib).mp (p.1.aligned ei)
  have bt := (p.1.2.2 ut b).mp (total_aligned_flip ub)
  have row := ge_touch bt ((d.edge ib xv).mp ix) tv
  exact ⟨J,i,u,b,wa_saturate p,⟨i,ei,fun _ => Iff.rfl⟩,
    ⟨a,ia,fun _ => Iff.rfl⟩,eu,ib,t,ut,fun z => (row z).symm⟩

theorem wa_forward (distinct : DistinctAxis Q e) (d : Bridge Q Q D)
    (w : wt_axis Q e o D) : wa_axis Q e o D := by
  refine ⟨distinct,?_⟩
  intro a ra
  rcases w a ra with eq|⟨H,J,x,y,p,h,xy,pin,u,v,eu,xv,hit⟩
  · exact .inl eq
  obtain ⟨i,ei,ia,ix⟩ := wa_reach p h xy pin
  exact .inr ⟨_,wa_square_of d p ei ia ix eu xv hit⟩

theorem wa_backward (ek : Q e k) (d : Bridge Q Q D)
    (w : wa_axis Q e o D) : wt_axis Q e o D := by
  intro a ra
  rcases w.2 a ra with eq|⟨H,J,i,u,b,p,ei,ia,eu,ib,ub⟩
  · exact .inl eq
  obtain ⟨x,kx⟩ := p.2.1.1 k
  obtain ⟨v,xv⟩ := d.left x
  have ix := p.2.2 ei kx ek
  obtain ⟨y,xy,pin⟩ := wa_positive w.1 ra p ei ia ix
  exact .inr ⟨H,J,x,y,p,⟨i,ei,ix⟩,xy,pin,u,v,eu,xv,b,ub,(d.edge ib xv).mp ix⟩

theorem wa_stage (sym : ∀ x y, Q x y → Q y x) (m : pmx_map Q M)
    (oe : M o e) (r : wa_axis Q e o D) (q : sx_quiet Q e f)
    (d : Bridge Q Q D) (fe : D f e) (split : ws_step Q e f M) : cpx_base Q e o M := by
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (split x y h).elim Or.inr (fun b => .inl b.1)⟩
  obtain ⟨b,be⟩ := (pmx_contact sym step q).1
  exact wt_stage sym m oe (wa_backward (sym _ _ be) d r) q d fe split

end

/-! ## ReturnBareCycle -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d h i m x y u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {M : X → X → Prop}
variable {A B H J P T : X → X → Prop}

/-- One choice of a repeated motion per radial destination suffices.
    Its witnesses at other points may depend on the chosen motion. -/
def ls_cycle (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨
    ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a ∧ ls_repeat Q e o i H

theorem ls_orders (base : cpx_base Q e o M) (cy : ls_cycle Q e o)
    (p : sc_pair Q A B) (r : sc_pair Q P T) : rs_natural Q A P := by
  obtain ⟨a,ea⟩ := p.1.1 e
  obtain ⟨ra,ne⟩ := ls_image base p ea
  obtain ⟨H,J,i,h,ei,ia,rep⟩ := (cy a ra).resolve_left ne
  exact fun xu xy yt uv => ls_promote base ((cpx_pairs base).1 H J h) ei ia rep
    p ea r xu xy yt uv

/-- The argument needs no recurrence or unit calibration. It restores
    the readings under independent left and right components. -/
theorem ls_every (base : cpx_base Q e o M) (cy : ls_cycle Q e o)
    (p : pmv_pair Q A B) (xu : A x u) (yv : B y v) : ent_same Q x y u v := by
  intro P T r
  have d := (cpx_pairs base).1 _ _ p
  have m := (cpx_pairs base).1 _ _ r
  obtain ⟨a,xa⟩ := m.1.1 x
  obtain ⟨b,ab⟩ := d.1.1 a
  obtain ⟨c,uc⟩ := m.1.1 u
  exact (ent_exact d m xa ab uc).mpr (ls_orders base cy d m xu xa ab uc) y v yv

theorem ls_repeat_of_orders (base : cpx_base Q e o M)
    (order : ∀ A B P T, sc_pair Q A B → sc_pair Q P T → rs_natural Q A P)
    (h : pmv_pair Q H J) (ei : H e i) : ls_repeat Q e o i H := by
  intro b rb
  rcases sgl_reach (sgl_required base) b rb with eq|⟨P,T,r,eb⟩
  · exact .inl eq
  obtain ⟨c,bc⟩ := h.1.1 b
  obtain ⟨d,id'⟩ := r.1.1 i
  have dc := order P T H J ((cpx_pairs base).1 _ _ r)
    ((cpx_pairs base).1 _ _ h) eb ei id' bc
  exact .inr ⟨_,_,_,wa_saturate r,⟨b,eb,fun _ => Iff.rfl⟩,⟨d,id',dc⟩,bc⟩

theorem ls_repeat_all (base : cpx_base Q e o M) (cy : ls_cycle Q e o)
    (h : pmv_pair Q H J) (ei : H e i) : ls_repeat Q e o i H :=
  ls_repeat_of_orders base (fun _ _ _ _ p r => ls_orders base cy p r) h ei

theorem ls_repeat_of_datum (base : cpx_base Q e o M) (ok : Concise.ContactInput.datum Q)
    (h : pmv_pair Q H J) (ei : H e i) : ls_repeat Q e o i H := by
  have good := pmx_contact_iff.mp (ent_iff.mp (sgl_iff.mp (sgl_literal.mp ok)))
  apply ls_repeat_of_orders base _ h ei
  intro A B P T m r x y u v t xu xy yt uv
  exact ent_orders good r m (x:=x) ⟨y,xy,yt⟩ ⟨u,xu,uv⟩

theorem ls_cycle_iff (fr : sgl_frame Q e o M) :
    ls_cycle Q e o ↔ Concise.ContactInput.datum Q := by
  have base := (ent_marked.mp (sgl_exact.mp fr)).1
  constructor
  · intro cy
    exact sgl_literal.mpr ⟨e,o,M,fr,fun _ d _ _ _ eu xv => ls_every base cy d eu xv⟩
  intro ok a ra
  rcases fr.2.2.2.1 a ra with eq|⟨H,J,x,y,p,h,xy,pin⟩
  · exact .inl eq
  obtain ⟨i,ei,ia⟩ := (sgl_witness p h xy pin).1
  exact .inr ⟨H,J,i,p,ei,ia,ls_repeat_of_datum base ok p ei⟩

end

/-! ## ReturnBareGrid -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a d i k x w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J : X → X → Prop}

/-- One repeated motion H and one intermediate point i per target.
    The special incoming case closes by two more steps of H. -/
def ls_grid (Q : X → X → Prop) (e o : X) (M D : X → X → Prop) :=
  DistinctAxis Q e ∧
  ∀ a, Radial Q e a → a=o ∨
    ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧
      D e u ∧ D i v ∧ H u v ∧
      (M a o → Chain H H a e) ∧ ls_repeat Q e o i H

theorem ls_axis (w : ls_grid Q e o M D) : wa_axis Q e o D := by
  refine ⟨w.1,?_⟩
  intro a ra
  rcases w.2 a ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,_⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv⟩

theorem ls_tests (w : ls_grid Q e o M D) : ls_cycle Q e o := by
  intro a ra
  rcases w.2 a ra with eq|⟨H,J,i,u,v,p,ei,ia,_,_,_,_,rep⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,p,ei,ia,rep⟩

theorem ls_recur (base : cpx_base Q e o M) (w : ls_grid Q e o M D) : rg_recur Q M := by
  obtain ⟨_,step,_⟩ := pmx_restore base
  obtain ⟨k,ko⟩ := step.1.2.1 o
  obtain ⟨rk,ne⟩ := ls_incoming base ko
  obtain ⟨H,J,i,_,_,p,ei,ik,_,_,_,close,_⟩ := (w.2 k rk).resolve_left ne
  exact (ls_period_iff base ko p ei ik).mpr (close ko)

theorem ls_grid_of (fr : sgl_frame Q e o M) (ok : Concise.ContactInput.datum Q)
    (d : Bridge Q Q D) (turn : sgl_row Q e D) : ls_grid Q e o M D := by
  obtain ⟨base,rec⟩ := ent_marked.mp (sgl_exact.mp fr)
  have r := wa_forward (wa_distinct fr) d (wt_required fr.2.2.2.1 d turn)
  refine ⟨r.1,?_⟩
  intro a ra
  rcases r.2 a ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,
    fun ao => (ls_period_iff base ao p ei ia).mp rec,ls_repeat_of_datum base ok p ei⟩

theorem ls_step (base : cpx_base Q e o M) (rec : rg_recur Q M)
    (split : ws_step Q e f M) : sgl_step Q e f M := by
  obtain ⟨_,step,_⟩ := pmx_restore base
  obtain ⟨k,ko⟩ := step.1.2.1 o
  obtain ⟨rk,ne⟩ := ls_incoming base ko
  obtain ⟨zero,_,axis,_⟩ := ent_facts base
  have ke := (step.2.2 _ _ ko).resolve_right (fun ⟨t,_,ot⟩ => zero t ot)
  intro x u xu
  rcases split x u xu with hit|⟨xe,rx|rest⟩
  · exact .inl hit
  · have row : SameRow Q k x := sgl_project (sgl_required base) ke xe rk rx
    have eq := ((axis k rk).resolve_left ne).2 x row
    exact .inr ⟨xe,.inl ⟨rx,eq.symm ▸ (sgl_calibrate base).mp rec k ko⟩⟩
  exact .inr ⟨xe,.inr rest⟩

end

/-! ## ReturnBareMarked -/
section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o b d k m x y w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A B : X → X → Prop}
variable {L : X → X → X → Prop}

/-- The local condition with all five geometric witnesses fixed. -/
def ls_marked (Q : X → X → Prop) (e o f : X) (M D : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
  sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ ws_step Q e f M ∧ ls_grid Q e o M D

theorem ls_base (w : ls_marked Q e o f M D) : cpx_base Q e o M := by
  obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
  exact wa_stage sym m oe (ls_axis g) q d fe s

/-- All entries are returned by the given turn as well as by every
    admissible pair. This also applies to negative readings. -/
theorem ls_universal (w : ls_marked Q e o f M D) :
    (∀ x y u v, D x u → D y v → ent_same Q x y u v) ∧
    ∀ A B, pmv_pair Q A B → ∀ x y u v, A x u → B y v → ent_same Q x y u v := by
  have b := ls_base w
  obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
  obtain ⟨_,k,ek⟩ := cpx_pairs b
  exact ⟨wt_restore sym m oe (wa_backward ek d (ls_axis g)) q d fe s,
    fun _ _ p _ _ _ _ xu yv => ls_every b (ls_tests g) p xu yv⟩

/-- The original requirements at the identical e, o, f, M and D. -/
theorem ls_fixed :
    ls_marked Q e o f M D ↔
      (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧ sgl_axis Q e o ∧
      sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ sgl_row Q e D ∧
      sgl_step Q e f M ∧ ∀ A, pmv_pair Q A A → sgl_row Q e A := by
  constructor
  · intro w
    have base := ls_base w
    obtain ⟨drow,all⟩ := ls_universal w
    obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
    exact ⟨sym,m,oe,sgl_required base,q,d,fe,drow e,ls_step base (ls_recur base g) s,
      fun _ p => all _ _ p e⟩
  rintro ⟨sym,m,oe,r,q,d,fe,t,s,all⟩
  have fr : sgl_frame Q e o M := ⟨sym,m,oe,r,f,D,q,d,fe,t,s⟩
  exact ⟨sym,m,oe,q,d,fe,ws_forget s,ls_grid_of fr (sgl_literal.mpr ⟨e,o,M,fr,all⟩) d t⟩

theorem ls_frame :
    (∃ f D, ls_marked Q e o f M D) ↔
    sgl_frame Q e o M ∧ ∀ A, pmv_pair Q A A → sgl_row Q e A := by
  constructor
  · rintro ⟨f,D,w⟩
    obtain ⟨sym,m,oe,r,q,d,fe,t,s,all⟩ := ls_fixed.mp w
    exact ⟨⟨sym,m,oe,r,f,D,q,d,fe,t,s⟩,all⟩
  rintro ⟨⟨sym,m,oe,r,f,D,q,d,fe,t,s⟩,all⟩
  exact ⟨f,D,ls_fixed.mpr ⟨sym,m,oe,r,q,d,fe,t,s,all⟩⟩

theorem ls_pointed :
    (∃ o M f D, ls_marked Q e o f M D) ↔ ∃ K L, rf_solution Q e K L :=
  (exists_congr fun _ => exists_congr fun _ => ls_frame).trans pure_pointed_iff

theorem ls_input :
    (∃ e o M f D, ls_marked Q e o f M D) ↔ Concise.ContactInput.datum Q :=
  (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ls_frame).trans sgl_literal.symm

end

/-! ## ReturnBareLiteral -/
section
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b d i j l m x w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {V : X → X → Prop}
variable {L : X → X → X → Prop}

/-- The only unpacking beyond definitional equality is the Bridge
    record for the transverse turn and for individual displacements. -/
theorem ls_literal :
    Concise.ContactInput.squares Q ↔ ∃ e o M f D, ls_marked Q e o f M D := by
  constructor
  · rintro ⟨e,o,M,f,D,sym,m,oe,q,⟨l,n,d⟩,fe,split,g⟩
    refine ⟨e,o,M,f,D,sym,m,oe,q,⟨l,n,d⟩,fe,?_,g⟩
    intro x u xu
    rcases split _ _ xu with hit|⟨xe,rx|⟨t,a,V,r,s,⟨i,j,p⟩,v,w⟩⟩
    · exact .inl hit
    · exact .inr ⟨xe,.inl rx⟩
    exact .inr ⟨xe,.inr ⟨t,a,V,r,s,⟨i,j,p⟩,v,w⟩⟩
  rintro ⟨e,o,M,f,D,sym,m,oe,q,d,fe,split,g⟩
  refine ⟨e,o,M,f,D,sym,m,oe,q,⟨d.left,d.right,fun a b => d.edge a b⟩,fe,?_,g⟩
  intro x u xu
  rcases split _ _ xu with hit|⟨xe,rx|⟨t,a,V,r,s,b,v,w⟩⟩
  · exact .inl hit
  · exact .inr ⟨xe,.inl rx⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,r,s,⟨b.left,b.right,fun i j => b.edge i j⟩,v,w⟩⟩

theorem ls_equivalent :
    Concise.ContactInput.squares Q ↔ Concise.ContactInput.datum Q :=
  ls_literal.trans ls_input

theorem ls_solution :
    Concise.ContactInput.squares Q ↔ ∃ e K L, rf_solution Q e K L :=
  ls_literal.trans (exists_congr fun _ => ls_pointed)

end

/-! ## ReturnBarePartial -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a c d h i k m x y w u v : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J : X → X → Prop}

/-- Exactly the local statement with the last repetition clause erased. -/
def ls_partial (Q : X → X → Prop) (e o f : X) (M D : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
  sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ ws_step Q e f M ∧
  DistinctAxis Q e ∧
  ∀ a, Radial Q e a → a=o ∨
    ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧
      D e u ∧ D i v ∧ H u v ∧ (M a o → Chain H H a e)

theorem ls_forget (w : ls_marked Q e o f M D) : ls_partial Q e o f M D := by
  obtain ⟨sym,m,oe,q,d,fe,s,r,g⟩ := w
  refine ⟨sym,m,oe,q,d,fe,s,r,?_⟩
  intro a ra
  rcases g _ ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,c,_⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,c⟩

theorem ls_partial_frame (h : ls_partial Q e o f M D) : sgl_frame Q e o M := by
  obtain ⟨sym,m,oe,q,d,fe,s,r,g⟩ := h
  have ax : wa_axis Q e o D := by
    refine ⟨r,?_⟩
    intro a ra
    rcases g a ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,_⟩
    · exact .inl eq
    exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv⟩
  have base := wa_stage sym m oe ax q d fe s
  obtain ⟨k,ko⟩ := m.2.1 o
  obtain ⟨rk,ne⟩ := ls_incoming base ko
  obtain ⟨H,J,i,_,_,p,ei,ik,_,_,_,close⟩ := (g k rk).resolve_left ne
  exact sgl_exact.mpr (ent_marked.mpr ⟨base,(ls_period_iff base ko p ei ik).mpr (close ko)⟩)

/-- In the presence of the other local conditions, allowing the
    repetition witnesses to be independent gives the same answer. -/
theorem ls_joint : ls_marked Q e o f M D ↔ ls_partial Q e o f M D ∧ ls_cycle Q e o := by
  constructor
  · exact fun w => ⟨ls_forget w,ls_tests w.2.2.2.2.2.2.2⟩
  rintro ⟨part,cy⟩
  have base := (ent_marked.mp (sgl_exact.mp (ls_partial_frame part))).1
  obtain ⟨sym,m,oe,q,d,fe,s,r,g⟩ := part
  refine ⟨sym,m,oe,q,d,fe,s,r,?_⟩
  intro a ra
  rcases g _ ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,c⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,c,ls_repeat_all base cy p ei⟩

end

/-! ## ReturnOnePhase -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d i j z w t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A B H J P T : X → X → Prop}

/-- Any distinguishing pair can be fixed before testing a single path. -/
def op_phase (Q : X → X → Prop) (e : X) (P : X → X → Prop) :=
  ∃ T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ i≠j

theorem op_prepare (fr : sgl_frame Q e o M) : ∃ P, op_phase Q e P := by
  obtain ⟨base,r⟩ := ent_marked.mp (sgl_exact.mp fr)
  obtain ⟨P,T,i,j,p,ei,je,ne⟩ := phl_motion ⟨cpx_read base,r⟩
  exact ⟨P,T,i,j,pmv_of p,ei,je,fun eq => ne (eq ▸ (show SameRow Q i i from fun _ => Iff.rfl))⟩

theorem op_link (fr : sgl_frame Q e o M) (phase : op_phase Q e P) :
    Concise.ContactInput.squares Q ↔ phl_read Q e P := by
  obtain ⟨base,r⟩ := ent_marked.mp (sgl_exact.mp fr)
  obtain ⟨T,i,j,t,ei,je,ne⟩ := phase
  have p := (cpx_pairs base).1 _ _ t
  have sep : ¬ SameRow Q i j := fun row => ne (ent_row_pin base (ls_image base p ei).1 row).symm
  exact ls_equivalent.trans (sgl_literal.trans (sgl_iff.trans (ent_iff.trans
    (pmx_contact_iff.trans (cpx_exact.trans (phl_marked ⟨cpx_read base,r⟩ p ei je sep))))))

/-- Each nonzero target supplies just one pair, with no quantification
    over other targets or over motions. -/
def op_cycle (Q : X → X → Prop) (e o : X) (P : X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨
    ∃ A B, pmv_pair Q A B ∧ A e a ∧ op_path P A B e a

theorem op_read (base : cpx_base Q e o M) (phase : op_phase Q e P)
    (cycle : op_cycle Q e o P) : phl_read Q e P := by
  obtain ⟨T,_,_,r,_⟩ := phase
  intro H J q
  obtain ⟨a,ha⟩ := q.1.1 e
  obtain ⟨ra,ne⟩ := ls_image base q ha
  obtain ⟨A,B,p,ea,path⟩ := (cycle a ra).resolve_left ne
  obtain ⟨b,c,d,z,be,bc,cz,da,dz⟩ :=
    op_replace base ((cpx_pairs base).1 _ _ r) ((cpx_pairs base).1 _ _ p) q ea ha path
  exact ⟨z,z,⟨c,⟨b,be,bc⟩,cz⟩,⟨a,ha,d,da,dz⟩,fun _ => Iff.rfl⟩

theorem op_every (fr : sgl_frame Q e o M) (phase : op_phase Q e P)
    (ok : Concise.ContactInput.squares Q) (p : pmv_pair Q A B) (ea : A e a) :
    op_path P A B e a := by
  have read := (op_link fr phase).mp ok
  have base := (ent_marked.mp (sgl_exact.mp fr)).1
  obtain ⟨_,_,_,r,_⟩ := phase
  exact op_from_read base ((cpx_pairs base).1 _ _ r) read ((cpx_pairs base).1 _ _ p) ea

theorem op_exact (fr : sgl_frame Q e o M) (phase : op_phase Q e P) :
    op_cycle Q e o P ↔ Concise.ContactInput.squares Q := by
  have base := (ent_marked.mp (sgl_exact.mp fr)).1
  constructor
  · exact fun cy => (op_link fr phase).mpr (op_read base phase cy)
  intro ok a ra
  rcases sgl_reach (sgl_required base) a ra with eq|⟨A,B,p,ea⟩
  · exact .inl eq
  exact .inr ⟨A,B,p,ea,op_every fr phase ok p ea⟩

theorem op_independent (part : ls_partial Q e o f M D) :
    (∃ P, op_phase Q e P) ∧
    ∀ P, op_phase Q e P → (ls_marked Q e o f M D ↔ op_cycle Q e o P) := by
  have fr := ls_partial_frame part
  refine ⟨op_prepare fr,fun _ phase => ?_⟩
  apply Iff.trans _ (op_exact fr phase).symm
  exact ⟨fun w => ls_literal.mpr ⟨e,o,M,f,D,w⟩,
    fun ok => ls_joint.mpr ⟨part,(ls_cycle_iff fr).mpr (ls_equivalent.mp ok)⟩⟩

end

/-! ## ReturnPointEvaluation -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i k l m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M H J : X → X → Prop}

/-- Local squares before imposing any separation of names. -/
def pt_local (Q : X → X → Prop) (e o f : X) (M D : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
  sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ ws_step Q e f M ∧
  ∀ a, Radial Q e a → a=o ∨
    ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧
      D e u ∧ D i v ∧ H u v ∧
      (M a o → Chain H H a e) ∧ ls_repeat Q e o i H

/-- Each admissible motion has a single output at the reference.
    Its outputs at other inputs need not be unique. -/
def pt_evaluate (Q : X → X → Prop) (e : X) :=
  ∀ H J, pmv_pair Q H J → ∀ x y, H e x → H e y → x=y

theorem pt_required (w : ls_marked Q e o f M D) : pt_evaluate Q e := by
  have b := ls_base w
  intro H J pair x y ex ey
  have m := (cpx_pairs b).1 H J pair
  exact w.2.2.2.2.2.2.2.1 (ls_image b m ey).1 (sc_row m ex ey)

/-- Adding an alias to the output of a composed action preserves
    admissibility. Single-valuedness at the unit therefore removes
    the alias at the reached point. -/
theorem pt_pin (ev : pt_evaluate Q e) (p : pmv_pair Q H J)
    (ei : H e i) (ia : H i a) (row : SameRow Q z a) : z=a := by
  have pair := wa_saturate (pmv_join p p)
  exact ev _ _ pair z a ⟨a,⟨i,ei,ia⟩,fun t => (row t).symm⟩
    ⟨a,⟨i,ei,ia⟩,fun _ => Iff.rfl⟩

theorem pt_stage (localtest : pt_local Q e o f M D) (ev : pt_evaluate Q e) :
    cpx_base Q e o M := by
  obtain ⟨sym,m,oe,q,d,fe,split,grid⟩ := localtest
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (split x y h).elim Or.inr (fun b => .inl b.1)⟩
  obtain ⟨k,ke⟩ := (pmx_contact sym step q).1
  refine wt_stage sym m oe ?_ q d fe split
  intro a ra
  rcases grid a ra with eq|⟨H,J,i,u,b,p,ei,ia,eu,ib,ub,_⟩
  · exact .inl eq
  obtain ⟨x,kx⟩ := p.2.1.1 k
  obtain ⟨v,xv⟩ := d.left x
  have ix := p.2.2 ei kx (sym _ _ ke)
  obtain ⟨y,xy,_,row⟩ := wa_row p ei ia ix
  exact .inr ⟨H,J,x,y,p,⟨i,ei,ix⟩,xy,fun z l h => pt_pin ev p ei ia (row z l h),
    u,v,eu,xv,b,ub,(d.edge ib xv).mp ix⟩

theorem pt_evaluation_iff :
    ls_marked Q e o f M D ↔ pt_local Q e o f M D ∧ pt_evaluate Q e := by
  constructor
  · intro w
    refine ⟨?_,pt_required w⟩
    obtain ⟨sym,m,oe,q,d,fe,s,_,g⟩ := w
    exact ⟨sym,m,oe,q,d,fe,s,g⟩
  rintro ⟨test,ev⟩
  obtain ⟨zero,_,seed⟩ := rdr_geometry (cpx_read (pt_stage test ev))
  obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := test
  exact ⟨sym,m,oe,q,d,fe,s,
    fun r t => rs_names zero (ex_live_e seed.1 seed.2.1) seed.2.2.1 r t,g⟩

end

/-! ## ReturnPointColumn -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o b h k m x y w t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M H J : X → X → Prop}

/-- One incidence detects the name on the reference line. Only
    columns with actual hits need a test. -/
def pt_column (Q : X → X → Prop) (e : X) :=
  ∀ x y t, Aligned Q e x → Aligned Q e y → Q x t → Q y t → x=y

theorem pt_column_iff :
    ls_marked Q e o f M D ↔ pt_local Q e o f M D ∧ pt_column Q e := by
  constructor
  · intro w
    have base := ls_base w
    obtain ⟨_,ne,axis,_⟩ := ent_facts base
    refine ⟨(pt_evaluation_iff.mp w).1,?_⟩
    intro x y t ex ey xt yt
    have rx := co_radial axis ne ex
    have ry := co_radial axis ne ey
    exact w.2.2.2.2.2.2.2.1 ry (sgl_project (sgl_required base) xt yt rx ry)
  rintro ⟨test,pin⟩
  refine pt_evaluation_iff.mpr ⟨test,?_⟩
  obtain ⟨sym,m,oe,q,_,_,split,_⟩ := test
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (split x y h).elim Or.inr (fun b => .inl b.1)⟩
  obtain ⟨k,ke⟩ := (pmx_contact sym step q).1
  intro H J p x y ex ey
  obtain ⟨t,kt⟩ := p.2.1.1 k
  have ek := sym _ _ ke
  exact pin x y t (p.1.aligned ex) (p.1.aligned ey) (p.2.2 ex kt ek) (p.2.2 ey kt ek)

end

/-! ## ReturnPointIncoming -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j k l m x y w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {s g : X}
variable {r q : X}

/-- Before any cycle is imposed, the incoming source can already be
    identified solely by its location and one contact. -/
theorem pt_incoming (b : cpx_base Q e o M) (x : X) :
    M x o ↔ Radial Q e x ∧ Q x e := by
  obtain ⟨sym,step,_⟩ := pmx_restore b
  have contact {a} (ao : M a o) : Q a e :=
    (step.2.2 _ _ ao).resolve_right (fun ⟨t,_,ot⟩ => (ent_facts b).1 t ot)
  refine ⟨fun xo => ⟨(ls_incoming b xo).1,contact xo⟩,?_⟩
  rintro ⟨rx,xe⟩
  obtain ⟨k,ko⟩ := step.1.2.1 o
  have eq := ent_pin b rx (ls_incoming b ko).1
    ((ent_cell b (sym _ _ xe)).mpr (sym _ _ (contact ko)))
  exact eq ▸ ko

/-- The grid can be specified independently of the shift. -/
def pt_grid (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  DistinctAxis Q e ∧
  ∀ a, Radial Q e a → a=o ∨
    ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧
      D e u ∧ D i v ∧ H u v ∧
      (Q a e → Chain H H a e) ∧ ls_repeat Q e o i H

theorem pt_grid_equiv (b : cpx_base Q e o M) :
    pt_grid Q e o D ↔ ls_grid Q e o M D := by
  constructor
  · rintro ⟨dist,g⟩
    refine ⟨dist,?_⟩
    intro a ra
    rcases g a ra with eq|⟨H,J,i,u,v,p,r,t,j,l,h,cy,rep⟩
    · exact .inl eq
    exact .inr ⟨H,J,i,u,v,p,r,t,j,l,h,fun ao => cy ((pt_incoming b a).mp ao).2,rep⟩
  rintro ⟨dist,g⟩
  refine ⟨dist,?_⟩
  intro a ra
  rcases g a ra with eq|⟨H,J,i,u,v,p,r,t,j,l,h,cy,rep⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,u,v,p,r,t,j,l,h,fun ae => cy ((pt_incoming b a).mpr ⟨ra,ae⟩),rep⟩

theorem pt_grid_axis (g : pt_grid Q e o D) : wa_axis Q e o D :=
  ls_axis (M := fun a _ => Q a e) g

theorem pt_marked_grid :
    ls_marked Q e o f M D ↔
    (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
    sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ ws_step Q e f M ∧ pt_grid Q e o D := by
  constructor
  · intro w
    have b := ls_base w
    obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
    exact ⟨sym,m,oe,q,d,fe,s,(pt_grid_equiv b).mpr g⟩
  rintro ⟨sym,m,oe,q,d,fe,s,g⟩
  have b := wa_stage sym m oe (pt_grid_axis g) q d fe s
  exact ⟨sym,m,oe,q,d,fe,s,(pt_grid_equiv b).mp g⟩

end

/-! ## ReturnOneGrid -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i k m x y z w u v t : X}
open OrbitTest
open RayCycle Temperature Ordered
open ScriptSign
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P : X → X → Prop}

/-- Only one comparison of the two orders is needed for each
    destination. The phase is shared across the entire axis. -/
def op_grid (Q : X → X → Prop) (e o : X) (D P : X → X → Prop) :=
  pt_column Q e ∧ op_phase Q e P ∧
  ∀ a, Radial Q e a → a=o ∨
    ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧ D e u ∧ D i v ∧ H u v ∧
      (Q a e → Chain H H a e) ∧ op_path P (Chain H H) (Chain J J) e a

theorem op_project (g : op_grid Q e o D P) : op_cycle Q e o P := by
  intro a ra
  rcases g.2.2 a ra with eq|⟨H,J,i,u,v,p,ei,ia,_,_,_,_,path⟩
  · exact .inl eq
  exact .inr ⟨_,_,pmv_join p p,⟨i,ei,ia⟩,path⟩

/-- The one-column separation test supplies the required
    identification before using either recurrence or cyclicity. -/
theorem op_axis (g : op_grid Q e o D P) (d : Bridge Q Q D) (ek : Q e k) :
    wt_axis Q e o D := by
  intro a ra
  rcases g.2.2 a ra with eq|⟨H,J,i,u,b,p,ei,ia,eu,ib,ub,_⟩
  · exact .inl eq
  obtain ⟨x,kx⟩ := p.2.1.1 k
  obtain ⟨v,xv⟩ := d.left x
  have ix := p.2.2 ei kx ek
  obtain ⟨y,xy,ay,_⟩ := wa_row p ei ia ix
  exact .inr ⟨H,J,x,y,p,⟨i,ei,ix⟩,xy,
    fun z ez zy => g.1 z a y ez ⟨a,ra,fun _ => Iff.rfl⟩ zy ay,
    u,v,eu,xv,b,ub,(d.edge ib xv).mp ix⟩

theorem op_partial (sym : ∀ x y, Q x y → Q y x)
    (m : pmx_map Q M) (oe : M o e) (q : sx_quiet Q e f)
    (d : Bridge Q Q D) (fe : D f e) (s : ws_step Q e f M)
    (g : op_grid Q e o D P) : ls_partial Q e o f M D := by
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun b => .inl b.1)⟩
  obtain ⟨k,ke⟩ := (pmx_contact sym step q).1
  have base := wt_stage sym m oe (op_axis g d (sym _ _ ke)) q d fe s
  obtain ⟨z,_,seed⟩ := rdr_geometry (cpx_read base)
  refine ⟨sym,m,oe,q,d,fe,s,
    fun r t => rs_names z (ex_live_e seed.1 seed.2.1) seed.2.2.1 r t,?_⟩
  intro a ra
  rcases g.2.2 a ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,cy,_⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,fun ao => cy ((pt_incoming base a).mp ao).2⟩

theorem op_build (w : ls_marked Q e o f M D) (phase : op_phase Q e P) :
    op_grid Q e o D P := by
  have fr := ls_partial_frame (ls_forget w)
  have ok := ls_literal.mpr ⟨e,o,M,f,D,w⟩
  refine ⟨(pt_column_iff.mp w).2,phase,?_⟩
  intro a ra
  rcases (pt_marked_grid.mp w).2.2.2.2.2.2.2.2 a ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,cy,_⟩
  · exact .inl eq
  exact .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,cy,
    op_every fr phase ok (pmv_join p p) ⟨i,ei,ia⟩⟩

theorem op_fixed :
    ls_marked Q e o f M D ↔
    (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
      sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ ws_step Q e f M ∧
      ∃ P, op_grid Q e o D P := by
  constructor
  · intro w
    obtain ⟨P,phase⟩ := (op_independent (ls_forget w)).1
    have g := op_build w phase
    obtain ⟨sym,m,oe,q,d,fe,s,_⟩ := w
    exact ⟨sym,m,oe,q,d,fe,s,P,g⟩
  rintro ⟨sym,m,oe,q,d,fe,s,P,g⟩
  exact ((op_independent (op_partial sym m oe q d fe s g)).2 P g.2.1).mpr (op_project g)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
