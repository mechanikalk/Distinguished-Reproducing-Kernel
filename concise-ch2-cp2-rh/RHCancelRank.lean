import RHCancelTransverse

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Every e-silent point has an f-silent representative on any
    direction meeting the unit. -/
theorem cancel_reference (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (fe : sx_quiet Q f e)
    (peak : ∀ x, Q x e → sx_quiet Q f x → Contact.Row Q x e)
    (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f)
    (trans : ∀ x, sx_quiet Q e x → Origin Q x ∨ ∃ H G, sc_pair Q H G ∧ H f x) (ke : Q k e)
    (ex : sx_quiet Q e x) : ∃ a, sx_quiet Q f a ∧ Same Q k x a := by
  have fo : sx_quiet Q f o := fun t _ => zero t
  rcases trans _ ex with z|⟨_,_,r,h⟩
  · exact ⟨o,fo,fun t _ => ⟨fun a => (z t a).elim,fun a => (zero t a).elim⟩⟩
  rcases vis k with fk|⟨_,_,i,p,ki,hit⟩
  · have row := peak k ke fk
    refine ⟨o,fo,?_⟩
    intro t kt
    have et := frame_direction.mpr (total_aligned_flip
      (am_along (total_aligned_flip (rw_align kt)) row))
    exact ⟨fun a => ((spin_quiet sym).mp ex t et a).elim,fun a => (zero t a).elim⟩
  obtain ⟨t,tf⟩ := p.2.1.2.1 f
  have tk := sym _ _ ((p.2.2 ki tf).mpr hit)
  have q := sc_join (sc_swap sym p) r
  obtain ⟨a,ea⟩ := q.1.1 e
  exact ⟨a,oc_quiet sym q ea fe,hs_pair_same sym (rb_shift_back q)
    ⟨f,tf,h⟩ ea (rb_shift_meet sym tk (sym _ _ ke))⟩

/-- A step from a point silent at e can reach every point with
    the same second reading and the prescribed unit contact. -/
theorem cancel_land (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (fe : sx_quiet Q f e)
    (eb : sx_quiet Q e b) (xe : Q x e) (bx : Same Q f b x) :
    LocalStep Q e f b x := by
  obtain ⟨_,d,de,df,_⟩ := total o
  have eo : Contact.A Q e o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  have fo : Contact.A Q f o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  exact ⟨d,de,df,(frame_directional sym).mpr bx,o,o,e,e,eo,
    (frame_directional sym).mpr (fun t et =>
      ⟨fun h => (eb t et h).elim,fun h => (zero t h).elim⟩),
    fo,fun _ _ => Iff.rfl,loop,(frame_directional sym).mpr (fun t ft =>
      ⟨fun h => (zero t h).elim,fun h => (fe t ft h).elim⟩),
    .inl (fun _ => Iff.rfl),fun _ _ => Iff.rfl,
    (frame_directional sym).mpr (rb_shift_meet sym xe loop)⟩

/-- At the unit column a single source b produces both candidates.
    Compare each to the same output of a silent representative. -/
theorem cancel_column (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (peak : ∀ x, Q x e → sx_quiet Q f x → Contact.Row Q x e)
    (m : StepForward Q e f (LocalStep Q e f)) (ff : Q f f) (fe : sx_quiet Q f e)
    (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f)
    (trans : ∀ x, sx_quiet Q e x → Origin Q x ∨ ∃ H G, sc_pair Q H G ∧ H f x)
    (xe : Q x e) (ye : Q y e) (xy : Same Q f x y) : Contact.Row Q x y := by
  obtain ⟨b,eb,xb⟩ := step_other sym loop run zero ff fe vis x
  have bx := cancel_land sym loop zero m.1 fe eb xe (fun t ft => (xb t ft).symm)
  have by' := cancel_land sym loop zero m.1 fe eb ye
    (fun t ft => (xb t ft).symm.trans (xy t ft))
  apply cancel_read sym loop run m.1 trans xy
  intro k ke
  obtain ⟨a,fa,ba⟩ := cancel_reference sym zero fe peak vis trans ke eb
  obtain ⟨v,av⟩ := m.1 a
  exact fun t kt =>
    (m.2.1 ke fa bx av ba t kt).trans (m.2.1 ke fa by' av ba t kt).symm

/-- For equal silent first readings, use the transverse classification.
    Otherwise move the shared contact to the unit column. -/
theorem cancel_rank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (peak : ∀ x, Q x e → sx_quiet Q f x → Contact.Row Q x e)
    (m : StepForward Q e f (LocalStep Q e f)) (ff : Q f f) (fe : sx_quiet Q f e)
    (vis : ∀ x, sx_quiet Q f x ∨ ∃ H G i, sc_pair Q H G ∧ H x i ∧ Q i f)
    (trans : ∀ x, sx_quiet Q e x → Origin Q x ∨ ∃ H G, sc_pair Q H G ∧ H f x) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  intro x y ex fx
  have same := (frame_directional sym).mp fx
  rcases lift_split loop (fun _ a => contact_reach sym loop run (frame_direction.mp a))
      (step_project m.1) x with miss|⟨t,et,xt⟩
  · have ey : sx_quiet Q e y := fun t et yt =>
      miss t et ((frame_directional sym).mp ex t et |>.mpr yt)
    apply cancel_read sym loop run m.1 trans same
    intro k ke
    rcases trans x miss with zx|⟨_,_,p,h⟩
    · rcases trans y ey with zy|⟨_,_,p,h⟩
      · exact fun t _ => ⟨fun a => (zx t a).elim,fun a => (zy t a).elim⟩
      obtain ⟨j,fj⟩ := p.2.1.1 f
      exact (zx j ((fx j (frame_direction.mpr (p.2.1.aligned fj))).mpr
        ((p.2.2 h fj).mp ff))).elim
    obtain ⟨j,fj⟩ := p.2.1.1 f
    have xj := (p.2.2 h fj).mp ff
    have yj := (fx j (frame_direction.mpr (p.2.1.aligned fj))).mp xj
    rcases trans y ey with zy|⟨_,_,q,g⟩
    · exact (zy j yj).elim
    have along := (p.1.2.2 h y).mp (total_aligned_flip (q.1.aligned g))
    exact fun t _ => ge_touch (total_aligned_flip along) xj yj t
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun z => z x (sym _ _ xt))
  obtain ⟨a,ax⟩ := p.2.1.2.1 x
  obtain ⟨b,by'⟩ := p.2.1.2.1 y
  have ae := sym _ _ ((p.2.2 h ax).mpr (sym _ _ xt))
  have be := sym _ _ ((p.2.2 h by').mpr (sym _ _ ((ex t et).mp xt)))
  have q := sc_swap sym p
  have ab := cancel_column sym loop run zero peak m ff fe vis trans ae be
    (hs_pair_same sym q ax by' same)
  exact rw_pair_congr q ax by' ab

#print axioms cancel_reference
#print axioms cancel_land
#print axioms cancel_column
#print axioms cancel_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
