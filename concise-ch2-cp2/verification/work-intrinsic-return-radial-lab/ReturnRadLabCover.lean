import ReturnRadLabShift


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

/-- The single pin also restricts all simultaneous contacts with
e and f to one row, once e has just one radial point. -/
theorem rad_both (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (fo : sx_quiet Q f o) (back : sx_quiet Q f e)
    (pin : ∀ z, sx_quiet Q f z → Q z e → z=u)
    (line : ∀ z, Radial Q e z → z=e) (xe : Q x e) (xf : Q x f) (ye : Q y e) (yf : Q y f) :
    SameRow Q x y := by
  have nf : ¬ Origin Q f := fun h => h x (sym _ _ xf)
  have ne := ex_live_e sym step
  have p := ir_parallel d.flip step.1
  obtain ⟨a,xa⟩ := p.total x
  obtain ⟨b,yb⟩ := p.total y
  have silence {v w} (vf : Q v f) (vw : ir_push (fun i j => D j i) M v w) :
      sx_quiet Q f w := by
    obtain ⟨i,j,vi,wj,ij⟩ := vw
    exact rr_quiet d.flip fe wj (((ex_contact_of sym step q).2 _ _ ij).mp
      ((d.edge vi fe).mp vf))
  have fa := silence xf xa
  have fb := silence yf yb
  have ab := (p.compare ne xa yb).mp (rb_shift_meet sym xe ye)
  apply dc_parallel_row sym (parallel_reverse p) xa yb
  rcases mt_decide sym step q a with ⟨t,rt,at'⟩|ea
  · have ae : Q a e := line t rt ▸ at'
    have eq := (pin _ fa ae).trans (pin _ fb ((ab e (.inl rfl)).mp ae)).symm
    exact eq ▸ (show SameRow Q a a from fun _ => Iff.rfl)
  exact rad_quiet_row sym step q nf fo back pin ea fa
    (fun t rt bt => ea _ rt ((ab t rt).mpr bt)) fb

/-- For a stationary covered direction, e meets itself and f meets
itself. A common neighbour would have three incident rows, although
every contact can be moved to e and e sees at most two rows. -/
theorem rad_no_cover (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (same : Same Q f o e) (pin : ∀ z, sx_quiet Q f z → Q z e → z=u) :
    ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a := by
  intro axes
  have ne := ex_live_e sym step
  have nf : ¬ Origin Q f := fun h => ne ((d.origin fe).mp h)
  have back := lc_reverse sym axes (lc_weak sym axes loc) q
  have fo : sx_quiet Q f o := fun t rt ot => back t rt ((same t rt).mp ot)
  apply rad_fixed sym step loc q nf fo back pin axes
  intro fixed
  have line (z : X) (rz : Radial Q e z) : z=e := by
    obtain ⟨_,_,p,ez⟩ := axes _ rz
    exact (rz.resolve_right (fun h => ne fun t et =>
      h ⟨t,et,(fixed _ _ p _ ez t).mp et⟩)).symm
  have row (z : X) (al : Aligned Q e z) : SameRow Q e z := by
    obtain ⟨b,rb,r⟩ := al
    exact line _ rb ▸ r
  have ee : Q e e := by
    rcases mt_decide sym step q e with ⟨t,r,et⟩|silent
    · exact line _ r ▸ et
    have ff := rr_quiet d.flip fe fe silent
    have ef := rad_quiet_row sym step q nf fo back pin silent back q ff
    have oe := ((ex_contact_of sym step q).2 _ _ step.2.1).mpr silent
    exact (fo f (.inl rfl) (sym _ _ ((ef _).mp (sym _ _ oe)))).elim
  have ff := (d.edge fe fe).mpr ee
  obtain ⟨x,xf⟩ := step.1.onto f
  have xe := ((ex_contact_of sym step q).2 _ _ xf).mpr q
  have decide (z : X) : Q z f ∨ sx_quiet Q f z := by
    obtain ⟨a,za⟩ := d.left z
    rcases mt_decide sym step q a with ⟨t,r,at'⟩|silent
    · exact .inl ((d.edge za fe).mpr (line _ r ▸ at'))
    exact .inr (rr_quiet d.flip fe za silent)
  have hit := (decide x).resolve_right (fun miss =>
    (rad_preserve step nf fo back xf).mp miss f (.inl rfl) ff)
  have apart : ¬ Q e f := back f (.inl rfl)
  obtain ⟨a,T,v,xa,ea⟩ := loc x xe
  obtain ⟨b,eb⟩ := v.left e
  obtain ⟨c,fc⟩ := v.left f
  have r := row _ ea
  have be := sym _ _ ((r b).mpr ((v.edge xa eb).mp xe))
  have ce := sym _ _ ((r c).mpr ((v.edge xa fc).mp hit))
  have split {i} (ie : Q i e) : i=e ∨ Q i f := by
    rcases decide i with h|h
    · exact .inr h
    exact .inl ((pin i h ie).trans (pin _ back ee).symm)
  have bc : ¬ Q b c := fun h => apart ((v.edge eb fc).mpr h)
  have bf := (split be).resolve_left (fun eq => bc (eq.symm ▸ sym _ _ ce))
  have cf := (split ce).resolve_left (fun eq => bc (eq.symm ▸ be))
  have sameBC := rad_both sym step q d fe fo back pin line be bf ce cf
  exact bc ((sameBC c).mpr ((v.edge fc fc).mp ff))

#print axioms rad_both
#print axioms rad_no_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
