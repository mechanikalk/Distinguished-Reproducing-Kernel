import ReturnReadingFrame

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

/-- The stationary exclusion argument only needs e to be separated in the two readings. -/
theorem cpx_exclude (sym : ∀ x y, Q x y → Q y x)
    (de : mt_st_dir Q e o) (m : Generation.Parallel Q M) (eo : M e o) (oe : M o e)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (axis : ∀ x, Radial Q e x → x=e ∨ x=o)
    (d : Bridge Q Q D) (fe : D f e)
    (iso : ∀ i, Same Q e e i → Same Q f e i → i=e)
    (h : Bridge Q Q H) (xo : H x o) (xe : Q x e) : False := by
  obtain ⟨t,et⟩ := h.left e
  have rot {U : X → X → Prop} {a b : X} (p : Bridge Q Q U) (ea : U e a) (ob : U o b) :=
    aw_rotation sym de m eo oe h et ((h.edge xo et).mp xe) p ea ob
  have cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, mt_st_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j := by
    intro i ei
    obtain ⟨u,_,v,iu,z,rz,row⟩ := loc i (sym _ _ ei)
    obtain ⟨_,p,fill⟩ := ex_bridge sym v
    have iz := fill _ _ _ iu (fun j => (row j).symm)
    rcases axis z rz with rfl|rfl
    · obtain ⟨b,bo⟩ := p.right o
      exact ⟨i,b,mt_st_bridge de p.flip iz bo,.inl rfl,rot p.flip iz bo⟩
    obtain ⟨a,ae⟩ := p.right e
    exact ⟨a,i,mt_st_bridge de p.flip ae iz,.inr rfl,rot p.flip ae iz⟩
  obtain ⟨j,jo⟩ := d.right o
  have fg := mt_st_bridge de d.flip fe jo
  have self : Bridge Q Q Eq :=
    ⟨fun w => ⟨w,rfl⟩,fun w => ⟨w,rfl⟩,by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  apply aw_free sym cover (rot self rfl rfl) de de fg iso
  intro N s hold swing
  apply aw_free sym cover (rot d.flip fe jo) de fg de (fun i q p => iso i p q)
  intro T r keep move
  exact aw_count sym cover de fg iso r move keep s swing hold

/-- If every pair fixes the reference there are only two points
on its axis. Projecting just the contacts of e excludes an occupied exception. -/
theorem cpx_immobile (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (ax : pj_axis Q e o)
    (proj : ∀ x y, Q x e → Q y e → Same Q f x y → SameRow Q x y)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (fixed : rb_still Q e) : Origin Q o := by
  have ne := ex_live_e sym step
  have neq := mt_ne step free
  have axis (x : X) (r : Radial Q e x) : x=e ∨ x=o := by
    rcases ax _ r with eq|⟨⟨_,_,p,ex⟩,_⟩
    · exact .inr eq
    have same := fixed _ _ p _ ex
    exact .inl (r.resolve_right fun h => ne fun t et => h ⟨t,et,(same _).mp et⟩).symm
  have contact := (ex_contact_of sym step q).2
  have no : ¬ Q o e := fun oe => (contact o e step.2.1).mp oe o (.inr miss) (sym _ _ oe)
  obtain ⟨t,r,et⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  have te := (axis _ r).resolve_right fun h => no (h ▸ sym _ _ et)
  have ee : Q e e := te ▸ et
  obtain ⟨y,ey⟩ := step.1.total e
  have ry : Radial Q e y := by
    right
    rintro ⟨k,ek,yk⟩
    have same := (step.1.compare (fun h => h e (sym _ _ ek)) step.2.1 ey).mpr (rb_shift_meet sym ek yk)
    exact miss ⟨k,ek,(same k (.inl rfl)).mpr ek⟩
  have yo := (axis _ ry).resolve_left fun eq => free (eq ▸ ey)
  subst y
  have oo := (contact e o ey).mp ee o (.inr miss)
  have iso (i) (a : Same Q e e i) (b : Same Q f e i) : i=e :=
    ((ax _ (.inl rfl)).resolve_left neq).2 _ (proj e i ee ((a _ (.inl rfl)).mp ee) b)
  intro label edge
  have dir : mt_st_dir Q e o := by
    refine ⟨ee,no,oo,⟨label,edge⟩,miss,?_,?_⟩
    · intro x rx
      rcases axis x rx with eq|eq
      · subst x
        exact .inl (fun _ => Iff.rfl)
      subst x
      exact .inr (fun _ => Iff.rfl)
    intro x
    obtain ⟨v,vx⟩ := step.1.onto x
    rcases step.2.2 _ _ vx with ve|⟨w,rw,xw⟩
    · exact .inr (.inr ((contact _ _ vx).mp ve))
    exact (axis w rw).elim (fun s => .inl (s ▸ xw)) (fun s => .inr (.inl (s ▸ xw)))
  have one (x : X) (xe : Q x e) : ∃ D, Bridge Q Q D ∧ D x e := by
    obtain ⟨a,H,h,xa,ea⟩ := loc x xe
    have away : a≠o := fun eq =>
      cpx_exclude sym dir step.1 ey step.2.1 loc axis d fe iso h (eq ▸ xa) xe
    exact ⟨H,h,((axis a (co_radial ax neq ea)).resolve_right away) ▸ xa⟩
  have two (x z : X) (ez : Q e z) (xz : Q x z) : ∃ D, Bridge Q Q D ∧ D x e := by
    obtain ⟨D,d,ze⟩ := one _ (sym _ _ ez)
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨T,m,ue⟩ := one u ((d.edge xu ze).mp xz)
    exact ⟨_,rr_compose d m,u,xu,ue⟩
  have only (x : X) (off : ¬ Q x x) : x=o := by
    refine (axis x (.inr ?_)).resolve_left (fun eq => off (eq.symm ▸ ee))
    rintro ⟨z,ez,xz⟩
    obtain ⟨_,d,xe⟩ := two x z ez xz
    exact off ((d.edge xe xe).mpr ee)
  let x := label
  have ox : Q o x := edge
  have rx : Radial Q e x := by
    right
    rintro ⟨z,ez,xz⟩
    obtain ⟨_,d,xe⟩ := two x z ez xz
    obtain ⟨b,ob⟩ := d.left o
    have bo := only b (fun loop => oo ((d.edge ob ob).mpr loop))
    exact no (bo ▸ (d.edge ob xe).mp ox)
  exact (axis x rx).elim (fun eq => no (eq ▸ ox)) (fun eq => oo (eq ▸ ox))

#print axioms cpx_exclude
#print axioms cpx_immobile
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
