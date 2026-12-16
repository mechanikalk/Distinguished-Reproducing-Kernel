import ReturnSingleReduced
import ReturnContactLabGrowth
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.TransverseLab.Three
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

variable {F : Type} [Skew F]




theorem single_axis : sgl_axis (Q (F:=F)) pe po := by
  intro a ra
  rcases radial_trial _ ra with eq|⟨H,J,p,_,pin⟩
  · exact .inl eq
  have m := upgrade p
  obtain ⟨ea,_,_⟩ := rg_target m pin
  have ek : Q (pe : Pt F) (-𝟭,𝟬,𝟬) := sym _ _ ((h_e _).trans rfl)
  obtain ⟨x,kx⟩ := p.2.1.1 (-𝟭,𝟬,𝟬)
  obtain ⟨y,xy⟩ := p.2.1.1 x
  have both := sc_double m
  have ay := (both.2.2 ea (show Chain J J (-𝟭,𝟬,𝟬) y from ⟨x,kx,xy⟩)).mp ek
  have only (z) (ez : Aligned Q pe z) (zy : Q z y) : z=a :=
    row_eq (ge_touch ((both.1.2.2 ea z).mp (total_aligned_flip ez)) zy ay)
  obtain ⟨i,ei,_⟩ := ea
  exact .inr ⟨H,J,x,y,p,⟨i,ei,p.2.2 ei kx ek⟩,xy,only⟩

theorem single_swap : sgl_row (Q (F:=F)) pe (act flip) := by
  intro x u v eu xv
  change flip pe=u at eu
  change flip x=v at xv
  subst u v
  exact entry_agreement.mpr (h_flip pe x).symm

theorem single_turn (x : Pt F) :
    ∃ a V, Bridge (Q (F:=F)) (Q (F:=F)) V ∧ V x a ∧ Radial Q pe a := by
  obtain ⟨g,onto,pres,b,hb⟩ := turn x
  have step : act g x (sm b pe) := hb.trans
    (pair_eq (mul1 _).symm (pair_eq (mul_zero _).symm (mul_zero _).symm))
  exact ⟨_,_,isometry onto pres,step,radial_sm _ _⟩

theorem single_unit (x : Pt F) (xo : act shift x po) : ent_same Q pe pe x x := by
  change shift x = po at xo
  have t : x.1 + 𝟭 = 𝟬 := congrArg Prod.fst xo
  have neg := neg_unique ((addC 𝟭 x.1).trans t)
  have tail : x.2 = TransverseLab.po := congrArg Prod.snd xo
  have eq : x=sm (-𝟭) pe := pair_eq (neg.trans (mul1 _).symm)
    (tail.trans (pair_eq (mul_zero _).symm (mul_zero _).symm))
  apply entry_agreement.mpr
  rw [eq,h_left,h_right,cjN,cj1,neg_mul,one_mul,mul_neg,mul1,neg_neg]

/-- Even if all individual turns are available, the condition on
the shifted transverse reading fails. -/
theorem single_obstruction (comm : ∀ a b : F, a*b=b*a) :
    let R := Q (F:=F)
    let M := act (shift (F:=F))
    (∀ x y, R x y → R y x) ∧ pmx_map R M ∧ M po pe ∧ sgl_axis R pe po ∧
    sx_quiet R pe pf ∧ Bridge R R (act flip) ∧ act flip (pf : Pt F) pe ∧
    sgl_row R pe (act flip) ∧
    (∀ x, M x po → ent_same R pe pe x x) ∧
    (∀ x u, M x u → (∃ t, Radial R pe t ∧ R u t) ∨ R x pe ∧
      ((Radial R pe x ∧ ent_same R pe pe x x) ∨
        ∃ a V, Bridge R R V ∧ V x a ∧ Radial R pe a)) ∧
    (∀ A B, pmv_pair R A B → ∀ x y u v, A x u → B y v → ent_same R x y u v) ∧
    ¬ sgl_step R pe pf M ∧ (∀ e o N, ¬ sgl_frame R e o N) ∧ ¬ sgl_datum R := by
  have no : ¬ sgl_step (Q (F:=F)) pe pf (act shift) := by
    intro split
    exact no_base <| (ent_marked.mp (sgl_exact.mp ⟨sym,pmx_of translated.1,translated.2.1,
      single_axis,pf,act flip,transverse,swap_action,rfl,single_swap,split⟩)).1
  refine ⟨sym,pmx_of translated.1,translated.2.1,single_axis,transverse,swap_action,rfl,
    single_swap,single_unit,?_,fun _ _ p _ _ _ _ a b => exact_return comm p a b,no,
    fun _ _ _ fr => no_base (ent_marked.mp (sgl_exact.mp fr)).1,fun h => no_input (sgl_iff.mp h)⟩
  intro x u xu
  exact (translated.2.2 _ _ xu).elim (fun xe => .inr ⟨xe,.inr (single_turn x)⟩) Or.inl

#print axioms single_axis
#print axioms single_swap
#print axioms single_turn
#print axioms single_unit
#print axioms single_obstruction
end Concise.TransverseLab.Three
