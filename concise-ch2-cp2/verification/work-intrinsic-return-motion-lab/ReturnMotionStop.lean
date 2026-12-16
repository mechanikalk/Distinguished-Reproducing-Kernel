import ReturnMotionTurnback

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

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
#print axioms pmr_stage
#print axioms pmr_empty
#print axioms pmr_still
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
