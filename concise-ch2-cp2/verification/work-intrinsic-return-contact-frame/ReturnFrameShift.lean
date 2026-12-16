import ReturnUnitRecord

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

#print axioms cf_moved
#print axioms cf_unfrozen
#print axioms cf_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
