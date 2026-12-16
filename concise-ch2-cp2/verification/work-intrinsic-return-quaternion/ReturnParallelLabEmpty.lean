import ReturnParallelLabShift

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
theorem pmx_fixed (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f)
    (joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a) : ¬¬ rb_still Q e := by
  have turn := lc_weak sym axes loc
  have back := lc_reverse sym axes turn q
  have pt : ¬¬ ∃ y, sx_quiet Q e y ∧ sx_quiet Q f y := by
    intro bad
    obtain ⟨a,r,ea⟩ := (pmx_decide sym step q e).resolve_right (fun s => bad ⟨e,s,back⟩)
    have off : ¬ Aligned Q e f := fun al =>
      lc_along sym axes turn (total_aligned_flip al) q a r ea
    have fa := lc_along sym axes turn (show Aligned Q e a from ⟨a,r,fun _ => Iff.rfl⟩) back
    exact pmx_common sym step turn axes q off (sym _ _ ea) fa
      (fun y ey fy => bad ⟨y,ey,fy⟩)
  intro bad
  apply pt
  rintro ⟨y,ey,fy⟩
  have fixed : rb_still Q y := fun _ _ p _ yz =>
    joint _ _ ey fy (oc_quiet sym p yz ey) (oc_quiet sym p yz fy)
  have lift (a : X) (D : X → X → Prop) (d : Bridge Q Q D) (ya : D y a)
      (ea : Aligned Q e a) : rb_still Q e := by
    have fixedA : rb_still Q a := by
      intro H J p z az
      obtain ⟨w,wz⟩ := d.right z
      exact (ir_push_row d ya wz).mp
        (fixed _ _ (ir_pair d.flip p) w ⟨a,z,ya,wz,az⟩)
    obtain ⟨_,_,p,v⟩ := ex_cover_axis axes ea
    intro H J h z ez t
    exact (fixedA _ _ (rb_shift_back p) _ v t).symm.trans
      (fixedA _ _ (sc_join (rb_shift_back p) h) _ ⟨e,v,ez⟩ t)
  apply turn y
  rintro ⟨a,D,d,ya,ea⟩
  exact bad (lift a D d ya ea)


/-- Under a moving pair, the exceptional label would have to be an
isolated loop if it had any positive comparison. Forward transport
cannot map any other row into that loop. -/
theorem pmx_empty (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f)
    (joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y)
    (ax : pj_axis Q e o) (move : ¬ rb_still Q e) : Origin Q o := by
  have axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a :=
    fun _ r => (ax _ r).imp id And.left
  have no : ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a :=
    fun axes => pmx_fixed sym step loc q joint axes move
  obtain ⟨ne,miss,_,fixed⟩ := cf_exception no axis
  obtain ⟨b,be⟩ := (pmx_contact sym step q).1
  have alone (x : X) (ox : Q o x) : x=o := by
    have stop := rb_still_next sym fixed ox
    have rx : Radial Q e x := by
      right
      rintro ⟨k,ek,xk⟩
      exact move (rb_still_next sym (rb_still_next sym stop xk) (sym _ _ ek))
    rcases axis x rx with eq|⟨_,_,p,ex⟩
    · exact eq
    have row := stop _ _ (rb_shift_back p) e ex
    obtain rfl := rx.resolve_right fun h => h ⟨b,sym _ _ be,(row b).mpr (sym _ _ be)⟩
    exact (move stop).elim
  intro r h
  have oo : Q o o := alone r h ▸ h
  have fo : f≠o := fun eq => q o (.inr miss) (eq.symm ▸ oo)
  have oe : ¬ Q o e := fun hit => ne (alone e hit)
  obtain ⟨t,rt,et⟩ := (step.2.2 _ _ step.2.1).resolve_left oe
  obtain ⟨_,_,p,pt⟩ := (axis _ rt).resolve_left (fun eq => oe (eq ▸ sym _ _ et))
  have out : ¬ Aligned Q e f := by
    intro ef
    obtain ⟨_,_,m,ef'⟩ := (axis _ (co_radial ax ne ef)).resolve_left fo
    exact oc_quiet sym (rb_shift_back m) ef' q t rt et
  obtain ⟨v,tv⟩ := step.1.1 t
  have vo : v≠o := fun eq => ((pmx_contact sym step q).2 _ _ tv).mp (sym _ _ et)
    o (.inr miss) (eq.symm ▸ oo)
  obtain ⟨x,xo⟩ := step.1.2.1 o
  have xne : x≠o := by
    intro eq
    subst x
    exact oe (sym _ _ ((pmx_row sym step.1 xo step.2.1 (fun _ => Iff.rfl) o).mp oo))
  have spread {i j u k} (io : M i o) (ju : M j u) (ik : Q i k) (jk : Q j k) : u=o := by
    have ko : Radial Q k o := by
      right
      rintro ⟨s,ks,os⟩
      have kEq := alone k (sym _ _ ((alone s os) ▸ ks))
      have ii := alone i (sym _ _ (kEq ▸ ik))
      subst i
      exact oe (sym _ _ ((pmx_row sym step.1 io step.2.1 (fun _ => Iff.rfl) o).mp oo))
    have same := step.1.2.2 (fun z => z i (sym _ _ ik)) io ju (rb_shift_meet sym ik jk)
    exact alone u (sym _ _ ((same _ ko).mp oo))
  have tx : Aligned Q t x :=
    ⟨x,.inr (fun ⟨k,tk,xk⟩ => vo (spread xo tv xk tk)),fun _ => Iff.rfl⟩
  have ex := total_aligned_flip ((p.1.2.2 pt x).mpr (total_aligned_flip tx))
  obtain ⟨_,_,l,px⟩ := (axis _ (co_radial ax ne ex)).resolve_left xne
  obtain ⟨u,fu⟩ := step.1.1 f
  have uo : u≠o := fun eq => out (total_aligned_flip ((p.1.2.2 pt f).mpr
    ⟨t,.inr (fun ⟨k,fk,tk⟩ => vo (spread (eq ▸ fu) tv fk tk)),fun _ => Iff.rfl⟩))
  exact out (total_aligned_flip ((l.1.2.2 px f).mpr
    ⟨x,.inr (fun ⟨k,fk,xk⟩ => uo (spread xo fu xk fk)),fun _ => Iff.rfl⟩))


#print axioms pmx_fixed
#print axioms pmx_empty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
