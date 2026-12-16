import ReturnStillImpossible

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

/-- The axis lists the accessible labels and pins their rows.
There is no compatibility test on products of the raising pairs. -/
def still_weak (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_step Q e o M ∧
  ∃ f D, sx_quiet Q e f ∧ pmv_turn Q D f e ∧ pj_axis Q e o ∧
    ∀ x u, M x u → Q x e → ∃ a V, pmv_turn Q V x a ∧ Aligned Q e a ∧
      (sx_quiet Q f u → ∀ y v, M y v → Q y e → sx_quiet Q f v →
        ∃ b, pmv_turn Q V y b ∧ Aligned Q e b)

theorem still_weak_axis (r : pj_axis Q e o) :
    ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  intro a ra
  rcases r _ ra with eq|⟨⟨H,J,p,ea⟩,_⟩
  · exact .inl eq
  exact .inr ⟨H,J,pmv_of p,ea⟩

theorem still_weak_project (r : pj_axis Q e o) (xe : Q x e) (ye : Q y e)
    (v : Bridge Q Q V) (xa : V x a) (ea : Aligned Q e a)
    (yb : V y b) (eb : Aligned Q e b) : SameRow Q x y := by
  obtain ⟨w,ew⟩ := v.left e
  have aw := (v.edge xa ew).mp xe
  have bw := (v.edge yb ew).mp ye
  apply (ir_push_row v xa yb).mpr
  rcases pmv_cover (still_weak_axis r) ea with oa|⟨_,_,p,h⟩
  · rcases pmv_cover (still_weak_axis r) eb with ob|⟨_,_,p,h⟩
    · exact fun t => (oa t).symm.trans (ob t)
    exact ge_touch ((p.1.2.2 h a).mp (total_aligned_flip ea)) aw bw
  exact ge_touch (total_aligned_flip ((p.1.2.2 h b).mp (total_aligned_flip eb))) aw bw

theorem still_weak_supply (h : still_weak Q e o M) :
    ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ pj_axis Q e o ∧
      (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
      (∀ x y u v, M x u → M y v → Q x e → Q y e →
        sx_quiet Q f u → sx_quiet Q f v → SameRow Q x y) ∧
      ∀ x y, sx_quiet Q e x → sx_quiet Q f x →
        sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
  obtain ⟨sym,step,f,D,q,d,r,turn⟩ := h
  have out := ge_off sym (pmv_live d (pmx_live sym step)) q
  have upgrade : ∀ V a b, pmv_turn Q V a b → Bridge Q Q V :=
    fun _ _ _ => pmv_bridge sym (still_weak_axis r) out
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
    exact still_weak_project r xe ye (upgrade _ _ _ k) k.1 ea l.1 eb
  have joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x →
      sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
    intro x y ex fx ey fy
    obtain ⟨a,ax⟩ := step.1.2.1 x
    obtain ⟨b,by'⟩ := step.1.2.1 y
    have contact := (pmx_contact sym step q).2
    exact pmx_row sym step.1 ax by'
      (proj a b x y ax by' ((contact _ _ ax).mpr ex) ((contact _ _ by').mpr ey) fx fy)
  exact ⟨f,D,q,v,d.1,r,loc,proj,joint⟩

/-- Forward-only displacement and the single joint silence class
already exclude a reference direction with just one reading besides silence. -/
theorem still_weak_partial (h : still_weak Q e o M) :
    ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a := by
  have sym := h.1
  have step := h.2.1
  obtain ⟨f,D,q,v,fe,_,loc,_,joint⟩ := still_weak_supply h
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
    have eq := joint z x ez fz qx (rr_quiet v.flip fe xy qy)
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
  exact cpx_partial sym ⟨pmr_parallel sym bin step.1,step.2⟩ loc q v fe
    (fun _ _ => pmr_binary_project sym step q bin joint w l) axes

theorem still_weak_exception (h : still_weak Q e o M) :
    e≠o ∧ (¬ ∃ z, Q e z ∧ Q o z) ∧ (¬ ∃ P R, sc_pair Q P R ∧ P e o) ∧
    rb_still Q o := by
  apply cf_exception (still_weak_partial h)
  obtain ⟨_,_,_,_,_,_,r,_⟩ := h
  exact fun a ra => (r a ra).imp id And.left

#print axioms still_weak
#print axioms still_weak_axis
#print axioms still_weak_project
#print axioms still_weak_supply
#print axioms still_weak_partial
#print axioms still_weak_exception
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
