import ReturnStillWeakBase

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


/-- The sign-free axis alone entails a blank origin, full reflection
of all forward parallel maps and the incidence seed. -/
theorem still_weak_read (h : still_weak Q e o M) :
    Origin Q o ∧ cf_seed Q e o M ∧ ∀ A, pmx_map Q A → Generation.Parallel Q A := by
  obtain ⟨f,D,q,d,fe,r,loc,_,joint⟩ := still_weak_supply h
  have zero := pmx_empty h.1 h.2.1 loc q joint r (still_weak_impossible h)
  exact ⟨zero,still_weak_seed h zero⟩

#print axioms still_weak_seed
#print axioms still_weak_zero
#print axioms still_weak_stop
#print axioms still_weak_impossible
#print axioms still_weak_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
