import SignedRawProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Line comparisons can be added in a fixed nonblank direction.
    The proof uses actual labels only as witnesses of the readings. -/
theorem hs_raw_add (w : rw_marked Q e o f M D P) (live : ¬ Origin Q i)
    (xu : Same Q i x u) (yv : Same Q i y v)
    (xy : IntrinsicSum Q x y a) (uv : IntrinsicSum Q u v b) : Same Q i a b := by
  obtain ⟨r,ui,_⟩ := ap_total w u i
  obtain ⟨s,vi,_⟩ := ap_total w v i
  obtain ⟨_,rs⟩ := (an_group w).reversible.toProbeSum.total r s
  exact ap_equal w live (ap_add w (ap_change w ui xu) (ap_change w vi yv) xy rs)
    (ap_add w ui vi uv rs)

/-- A reading which is zero on both coordinate directions is blank. -/
theorem hs_raw_blank (w : rw_marked Q e o f M D P)
    (xe : ap_value Q e o x e o) (xf : ap_value Q e o x f o) : Origin Q x := by
  obtain ⟨a,b,xa,xb,read⟩ := ah_coordinates w x
  have oa := ap_compat w (ap_zero w e) am_refl am_refl (ap_unique w xe xa)
  have ob := ap_compat w (ap_zero w f) am_refl am_refl (ap_unique w xf xb)
  exact (am_is_zero w).mpr ((read o).mpr ⟨oa,ob⟩)

/-- The original contact diagram characterizes additive opposition
    for every name on the scalar line. Its three directions can be
    taken to be f, e and e + f, which read b, a and a + b. -/
theorem hs_raw_mirror (w : rw_marked Q e o f M D P) (rx : Aligned Q e x) :
    (∃ i j d z, ¬ Origin Q i ∧ ¬ Origin Q j ∧ ¬ Origin Q d ∧
      (∀ w, Same Q i o w → Same Q d o w → Origin Q w) ∧
      Same Q i o x ∧ Same Q i o y ∧ Same Q j o z ∧ Same Q d x z ∧
      ∀ t, Same Q i z t → Same Q j y t → Same Q d o t) ↔
    IntrinsicSum Q x y o := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  constructor
  · rintro ⟨i,j,d,z,ni,nj,nd,cut,ox,oy,oz,xz,finish⟩
    obtain ⟨p,xy⟩ := g.reversible.toProbeSum.total x y
    obtain ⟨t,zy⟩ := g.reversible.toProbeSum.total z y
    have ip := hs_raw_add w ni ox oy (zero o).1 xy
    have it := hs_raw_add w ni (fun _ _ => Iff.rfl) oy (zero z).2 zy
    have jt := hs_raw_add w nj oz (fun _ _ => Iff.rfl) (zero y).1 zy
    have dt := finish t it jt
    have pt := hs_raw_add w nd xz (fun _ _ => Iff.rfl) xy zy
    have blank := cut p ip (fun a ra => (dt a ra).trans (pt a ra).symm)
    exact (ag_rows w am_refl am_refl ((am_is_zero w).mp blank)).mp xy
  intro xy
  have ne := pmx_live w.1 (ra_step w)
  have nf := af_live w
  obtain ⟨n,en,_⟩ := g.inverse e
  have ry := am_closed w ((an_left w en).mpr xy) rx
  have flat {a : X} (ra : Aligned Q e a) : ap_value Q e o a f o :=
    (ap_coordinates w (zero a).2 am_zero_left ra).2
  obtain ⟨d,ed⟩ := g.reversible.toProbeSum.total e f
  have nd : ¬ Origin Q d := by
    intro blank
    have ee := ah_add_right w (ap_scalar w am_unit) (flat am_unit) ed (zero e).2
    exact am_one_live w (ap_unique w ee (ap_null w blank e))
  obtain ⟨z,xz,_⟩ := am_total w rx f
  obtain ⟨ze,zf⟩ := ap_coordinates w (zero z).1 xz (am_null w)
  have xd := ah_add_right w (ap_scalar w rx) (flat rx) ed (zero x).2
  have zd := ah_add_right w ze zf ed (zero x).1
  refine ⟨f,e,d,z,nf,ne,nd,?_,ap_equal w nf (ap_zero w f) (flat rx),
    ap_equal w nf (ap_zero w f) (flat ry),ap_equal w ne (ap_zero w e) ze,
    ap_equal w nd xd zd,?_⟩
  · intro a fa da
    have af := ap_change w (ap_zero w f) (fun t rt => (fa t rt).symm)
    have ad := ap_change w (ap_zero w d) (fun t rt => (da t rt).symm)
    obtain ⟨b,ae,_⟩ := ap_total w a e
    have bo := ap_unique w (ah_add_right w ae af ed (zero b).2) ad
    exact hs_raw_blank w (ap_compat w ae am_refl am_refl bo) af
  intro t zt yt
  have tf := ap_change w zf (fun a ra => (zt a ra).symm)
  have te := ap_change w (ap_scalar w ry) (fun a ra => (yt a ra).symm)
  exact ap_equal w nd (ap_zero w d) (ah_add_right w te tf ed (an_swap w xy))

#print axioms hs_raw_add
#print axioms hs_raw_blank
#print axioms hs_raw_mirror
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
