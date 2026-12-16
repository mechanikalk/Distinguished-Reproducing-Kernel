import ReturnStillCount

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

theorem still_read (h : pmx_base Q e o M) :
    cpx_base Q e o M ∧ ∀ A, pmx_map Q A → Generation.Parallel Q A :=
  pmr_read h (still_impossible h)

theorem still_base : pmx_base Q e o M ↔ cpx_base Q e o M :=
  ⟨fun h => (still_read h).1,pmx_restore⟩

#print axioms still_silence
#print axioms still_impossible
#print axioms still_read
#print axioms still_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
