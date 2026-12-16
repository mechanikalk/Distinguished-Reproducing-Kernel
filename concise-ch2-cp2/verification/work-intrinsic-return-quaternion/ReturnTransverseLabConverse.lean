import ReturnTransverseLabObstruction
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.TransverseLab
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

/-- On the whole skew plane every first component of a paired
motion is multiplication on the left by a single nonzero scalar.
Only contact geometry is needed to identify the motion. -/
theorem paired_scalar {A B : Pt F → Pt F → Prop} (m : sc_pair Q A B) :
    ∃ a : F, a ≠ 𝟬 ∧ ∀ x y, A x y → y = sm a x := by
  obtain ⟨s,step,_,f,D,q,d,fe,_,keep⟩ := cpx_read (contact_base (F:=F))
  have axis := (rg_keep_axis keep).1
  have ne : (pe : Pt F) ≠ po := fun z => Skew.one_ne_zero (congrArg Prod.fst z)
  have nf : ¬ Origin Q f := fun z => ex_live_e s step ((d.origin fe).mp z)
  obtain ⟨u,eu⟩ := m.1.1 pe
  obtain ⟨a,ua⟩ := dep ne (co_radial axis ne (m.1.aligned eu))
  have na : a ≠ 𝟬 := by
    intro eq
    have uo : u = po := ua.trans (eq.symm ▸
      (show sm 𝟬 pe = (po : Pt F) from pair_eq (zero_mul _) (zero_mul _)))
    have zero : Origin Q (po : Pt F) := fun v edge => minus_live (edge.symm.trans (h_zero v))
    exact ex_live_e s step ((sc_origin m eu).mpr (uo.symm ▸ zero))
  refine ⟨a,na,?_⟩
  intro x y xy
  have eu' : act (sm a) pe u := ua.symm
  have ax : ∀ z, Radial Q pe z → z=(po : Pt F) ∨ ∃ P R, sc_pair Q P R ∧ P pe z :=
    fun _ r => (axis _ r).imp id And.left
  exact row_eq (ge_determined s ax (fun _ => co_radial axis ne) (ge_off s nf q)
    m (scalar_pair na) eu eu' (fun _ => Iff.rfl) xy (show act (sm a) x (sm a x) from rfl))

/-- Commuting scalars make the two orders of every pair of actions
agree at every input, for arbitrary choices of their outputs. -/
theorem paired_orders (comm : ∀ a b : F, a*b=b*a)
    {A B C D : Pt F → Pt F → Prop} {x y z : Pt F}
    (p : sc_pair Q A B) (q : sc_pair Q C D)
    (ac : Chain A C x y) (ca : Chain C A x z) : y=z := by
  obtain ⟨a,_,ma⟩ := paired_scalar p
  obtain ⟨b,_,mb⟩ := paired_scalar q
  obtain ⟨u,xu,uy⟩ := ac
  obtain ⟨v,xv,vz⟩ := ca
  rw [mb _ _ uy,ma _ _ xu,ma _ _ vz,mb _ _ xv,sm_mul,sm_mul,comm b a]

/-- A common preimage of the reference under the two product
orders gives a constant two-pass witness at the reference. -/
theorem commutation_suffices (comm : ∀ a b : F, a*b=b*a) :
    cpx_datum (Q (F:=F)) := by
  have base := cpx_read (contact_base (F:=F))
  have frame := rdr_marked.mp ⟨base,no_fixed⟩
  apply cpx_exact.mpr
  refine ⟨(rdr_products frame).mpr ?_,pe,po,act shift,base,no_fixed⟩
  intro D H d h
  obtain ⟨x,xe⟩ := (sc_join d h).1.2.1 pe
  obtain ⟨y,xy⟩ := (sc_join h d).1.1 x
  have eq := paired_orders comm d h xe xy
  subst y
  have hit : Q (pe : Pt F) (-𝟭,𝟬) := sym _ _ ((h_e _).trans rfl)
  exact ⟨pe,pe,pe,(-𝟭,𝟬),⟨x,xe,xy⟩,⟨x,xe,xy⟩,hit,hit⟩

theorem contact_iff_commutative :
    cpx_datum (Q (F:=F)) ↔ ∀ a b : F, a*b=b*a :=
  ⟨forces_commutation,commutation_suffices⟩

#print axioms paired_scalar
#print axioms paired_orders
#print axioms commutation_suffices
#print axioms contact_iff_commutative
end Concise.TransverseLab
