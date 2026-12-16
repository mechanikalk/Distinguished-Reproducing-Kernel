import ReturnContactLabTurns
import ReturnEntryDatum

/-! Verify the exact contact input on a skew Hermitian plane. -/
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

def act (g : Pt F → Pt F) (x y : Pt F) := g x=y

theorem isometry {g : Pt F → Pt F} (onto : ∀ y, ∃ x, g x=y)
    (pres : ∀ x y, h (g x) (g y) = h x y) : Bridge Q Q (act g) := by
  refine ⟨fun x => ⟨g x,rfl⟩,onto,?_⟩
  intro x y u v p r
  change g x=u at p
  change g y=v at r
  subst u v
  exact ⟨fun k => (pres x y).trans k,fun k => (pres x y).symm.trans k⟩

theorem scale_align {k x : Pt F} (a : F) (r : Aligned Q k x) :
    Aligned Q k (sm a x) := by
  obtain ⟨z,rz,eq⟩ := r
  obtain rfl := row_eq eq
  have decide : k=po ∨ k≠po := by
    rcases Skew.dec k.1 𝟬 with p|p
    · rcases Skew.dec k.2.1 𝟬 with q|q
      · rcases Skew.dec k.2.2 𝟬 with s|s
        · exact .inl (pair_eq p (pair_eq q s))
        exact .inr (fun e => s (congrArg (fun v => v.2.2) e))
      exact .inr (fun e => q (congrArg (fun v => v.2.1) e))
    exact .inr (fun e => p (congrArg Prod.fst e))
  rcases decide with rfl|nz
  · exact ⟨_,.inr (fun ⟨v,w,_⟩ => minus_live (w.symm.trans (h_zero v))),fun _ => Iff.rfl⟩
  obtain ⟨c,rfl⟩ := dep nz rz
  rw [sm_mul]
  exact ⟨_,radial_sm _ _,fun _ => Iff.rfl⟩

theorem line {a : F} (ha : a ≠ 𝟬) : LineMotion Q (act (sm a)) := by
  refine ⟨fun x => ⟨_,rfl⟩,fun y => ⟨sm (Skew.inv a) y,?_⟩,?_⟩
  · change sm a (sm (Skew.inv a) y)=y
    rw [sm_mul,mulI ha,sm_one]
  intro x y xy k
  change sm a x=y at xy
  subst y
  refine ⟨scale_align a,?_⟩
  intro v
  have t := scale_align (Skew.inv a) v
  rw [sm_mul,invM ha,sm_one] at t
  exact t

theorem scalar_pair {a : F} (ha : a ≠ 𝟬) :
    sc_pair Q (act (sm a)) (act (sm (Skew.inv a)⁎)) := by
  refine ⟨line ha,line (cj_live (inv_live ha)),?_⟩
  intro x y u v xu yv
  change sm a x=u at xu
  change sm (Skew.inv a)⁎ y=v at yv
  subst u v
  exact paired ha x y

theorem swap_action : Bridge (Q (F:=F)) Q (act flip) :=
  isometry (fun y => ⟨flip y,rfl⟩) h_flip

theorem swap_commutes (a : F) : rs_natural Q (act flip) (act (sm a)) := by
  intro x y u v t xu xy yt uv
  change flip x=u at xu
  change sm a x=y at xy
  change flip y=t at yt
  change sm a u=v at uv
  subst u y t v
  exact fun _ => Iff.rfl

theorem radial_trial : pmv_keep (Q (F:=F)) pe po (act flip) := by
  intro x rx
  obtain ⟨c,rfl⟩ := dep (fun z => Skew.one_ne_zero (congrArg Prod.fst z)) rx
  rcases Skew.dec c 𝟬 with rfl|nc
  · exact .inl (pair_eq (zero_mul _) (pair_eq (zero_mul _) (zero_mul _)))
  obtain ⟨a,sq⟩ := Skew.roots c
  change a*a=c at sq
  have ha : a ≠ 𝟬 := by
    intro eq
    rw [eq,zero_mul] at sq
    exact nc sq.symm
  have p := scalar_pair ha
  have hit : Q (pe : Pt F) (-𝟭,𝟬,𝟬) := sym _ _ ((h_e _).trans rfl)
  refine .inr ⟨_,_,pmv_of p,co_of_natural swap_action p (swap_commutes a) hit,?_⟩
  intro z retain
  have twice := sc_join p p
  obtain ⟨y,yz⟩ := twice.1.2.1 z
  have eq : y=pe := by
    apply kept
    intro t et
    obtain ⟨w,tw⟩ := twice.2.1.1 t
    exact (twice.2.2 yz tw).mpr (retain t w et tw)
  subst y
  have path : Chain (act (sm a)) (act (sm a)) pe (sm c pe) :=
    ⟨_,rfl,(sm_mul a a pe).trans (congrArg (fun u => sm u pe) sq)⟩
  exact row_eq (sc_row twice yz path)

theorem translated : ex_shift (Q (F:=F)) pe po (act shift) := by
  refine ⟨⟨fun x => ⟨_,rfl⟩,?_,?_⟩,pair_eq (zero_add _) rfl,?_⟩
  · intro y
    obtain ⟨u,hu⟩ := add_solve 𝟭 y.1
    exact ⟨(u,y.2),pair_eq ((addC u 𝟭).trans hu) rfl⟩
  · intro k x y u v nk xu yv
    change shift x=u at xu
    change shift y=v at yv
    subst u v
    have hk : k≠po := by
      intro eq
      subst k
      exact nk (fun a hit => minus_live (hit.symm.trans (h_zero a)))
    constructor
    · intro r
      apply same_of_value hk
      rw [h_shift,h_shift,same_value r]
    intro r
    have eq := same_value r
    rw [h_shift,h_shift] at eq
    exact same_of_value hk (add_cancel eq)
  intro x y xy
  change shift x=y at xy
  subst y
  rcases Skew.dec (h (shift x) pe) 𝟬 with z|z
  · rw [h_e] at z
    change x.1+𝟭=𝟬 at z
    exact .inl ((h_e x).trans (neg_unique ((addC 𝟭 x.1).trans z)))
  obtain ⟨a,ha⟩ := probe z
  exact .inr ⟨_,radial_sm a _,ha⟩

theorem no_fixed : rg_recur (Q (F:=F)) (act shift) := by
  intro x xx
  change shift x=x at xx
  have eq : x.1+𝟭=x.1 := congrArg Prod.fst xx
  exact (Skew.one_ne_zero (add_cancel (eq.trans (add0 _).symm))).elim


theorem silent {y x : Pt F} (nz : x≠po) (hx : h x y=𝟬) : sx_quiet Q x y := by
  intro t rt yt

  obtain ⟨c,rfl⟩ := dep nz rt
  have eq : h (sm c x) y= -𝟭 := sym _ _ yt
  rw [h_left,hx,mul_zero] at eq
  exact minus_live eq.symm

theorem transverse : sx_quiet (Q (F:=F)) pe pf := by
  apply silent (fun z => Skew.one_ne_zero (congrArg Prod.fst z))
  exact h_f _

theorem to_mark (x : Pt F) :
    ∃ a V, pmv_turn Q V x a ∧ Radial Q pe a := by
  obtain ⟨g,onto,pres,b,hb⟩ := turn x
  have step : act g x (sm b pe) := hb.trans
    (pair_eq (mul1 _).symm (pair_eq (mul_zero _).symm (mul_zero _).symm))
  exact ⟨_,_,pmv_turn_of (isometry onto pres) step,radial_sm _ _⟩

#print axioms act
#print axioms isometry
#print axioms scale_align
#print axioms line
#print axioms scalar_pair
#print axioms swap_action
#print axioms swap_commutes
#print axioms radial_trial
#print axioms translated
#print axioms no_fixed
#print axioms silent
#print axioms transverse
#print axioms to_mark
end Concise.TransverseLab.Three

