import RowAreaCycle
import RowProbe

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

variable {R₀ : X → X → X → X → Prop}

/-- Check totality, projection transport, the blank input, and contact
    exchange. Any displacement undoing the marked displacement on a
    shared contact must send the mark to the blank row at that mark. -/
def rax_rule (Q : X → X → Prop) (e o : X) (R₀ : X → X → X → X → Prop) :=
  rpb_test Q o R₀ ∧ ∀ n z, rf_cycle Q R₀ e n → R₀ n e e z → Origin Q z

/-- The return test in the rule is never vacuous. This implication
    precedes calibration and does not assume a nonzero response. -/
theorem rax_cycle (w : rw_marked Q e o f M D P) (p : rpb_test Q o R₀)
    (xt : IntrinsicSum Q x t o) : rf_cycle Q R₀ x t := by
  obtain ⟨k,nk,q⟩ := rsl_perp w x
  obtain ⟨v,kv⟩ := (ag_classify w k).resolve_left nk
  have vk := w.1 _ _ kv
  obtain ⟨u,m⟩ := p.1 x k v
  obtain ⟨a,b,c,ax,vb⟩ := rpb_include w p m
  have g := an_group w
  have uk : Q u k := by
    have xo : Same Q k x o := fun z rz =>
      ⟨fun hit => (q z rz hit).elim,fun hit => (g.origin z hit).elim⟩
    have bo := ad_compare w nk ax (am_zero_right w (ad_axis w ax)) xo
    have uv : Same Q k u v := g.reversible.compatible nk
      (fun _ _ => Iff.rfl) bo vb (g.reversible.zero g.origin v).2
    exact (uv k (.inl rfl)).mpr vk
  obtain ⟨z,h⟩ := p.1 t k u
  obtain ⟨i,j,d,it,uj⟩ := rpb_include w p h
  obtain ⟨l,vl,_⟩ := ap_total w v k
  obtain ⟨r,ur,_⟩ := ap_total w u k
  have rl := (ac_level w ur.1 vl.1 ((ap_contact vl).mp vk)).mpr ((ap_contact ur).mp uk)
  have ia := rpb_same w p (ap_compat w ur am_refl am_refl rl) vl d c
  have bj := ag_distrib w xt ax (am_move w it ia am_refl am_refl)
    (am_zero_right w (ad_axis w ax))
  exact ⟨k,v,u,z,vk,uk,m,h,g.single (az_rotate w vb bj uj) (g.reversible.zero g.origin v).2⟩

/-- A relational return at a single mark fixes the displacement
    simultaneously at all inputs. -/
theorem rax_force (w : rw_marked Q e o f M D P) (rule : rax_rule Q e o R₀) :
    raq_move Q e o R₀ := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨z,h⟩ := rule.1.1 n e e
  have oz := rule.2 n z (rax_cycle w rule.1 en) h
  obtain ⟨a,c,p,m,s⟩ := rpb_include w rule.1 h
  have hit : rmv_slide Q e o (rpb_coeff Q e R₀) n e e o :=
    ⟨a,c,p,m,(ag_rows w am_refl am_refl ((am_is_zero w).mp oz)).mp s⟩
  refine ⟨rule.1.1,?_⟩
  intro x y v u m
  obtain ⟨i,j,b,ix,vj⟩ := rpb_include w rule.1 m
  exact ⟨i,j,rmv_coefficient w (rpb_adj w rule.1) en hit b (ad_axis w ix),ix,vj⟩

theorem rax_rule_of_move (w : rw_marked Q e o f M D P) (r : raq_move Q e o R₀) :
    rax_rule Q e o R₀ := by
  refine ⟨⟨r.1,?_,?_,?_⟩,?_⟩
  · intro k x a y v u b nk h j sa
    obtain ⟨i,m,p,ix,vm⟩ := r.2 h
    obtain ⟨l,t,q,la,vt⟩ := r.2 j
    have ia := am_move w la (ap_unique w q p) am_refl am_refl
    exact (an_group w).reversible.compatible nk (fun _ _ => Iff.rfl)
      (ad_compare w nk ix ia sa) vm vt
  · intro y v u h
    obtain ⟨i,b,_,io,vb⟩ := r.2 h
    have ob := (am_is_zero w).mpr ((am_zero w io).mpr (.inr am_refl))
    exact (an_group w).single vb ((an_group w).reversible.zero ob v).2
  · intro x y v k u t h j
    obtain ⟨a,p,_⟩ := ap_total w u k
    obtain ⟨b,q,_⟩ := ap_total w v t
    exact (ap_contact p).trans ((rmv_adj w (r.2 h) (r.2 j) p q e).trans (ap_contact q).symm)
  intro n z cyc h
  have en := (raq_cycle w r).mp cyc
  exact (am_is_zero w).mpr (rmv_unique w (r.2 h) (rmv_collapse w en))

theorem rax_iff (w : rw_marked Q e o f M D P) :
    rax_rule Q e o R₀ ↔ raq_move Q e o R₀ :=
  ⟨rax_force w,rax_rule_of_move w⟩

#print axioms rax_rule
#print axioms rax_cycle
#print axioms rax_force
#print axioms rax_rule_of_move
#print axioms rax_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
