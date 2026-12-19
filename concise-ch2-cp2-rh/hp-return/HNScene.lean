import HNSample
import HNChart

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f : X}
variable {α : Type} {I : α → Prop} {ι ν : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A C : X → X → (α → X) → (α → X) → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {N : (X × (α → X)) × (X × (α → X))}

/-- The initial position is blank for both observers separately. -/
theorem hn_start_zero (w : rw_marked Q e o f M D P) (ready : HKReady Q e o I F ι A) :
    HNZero Q o (HNView Q e o I F (A o o) N) (HNInput Q e o ι) := by
  obtain ⟨idx,_,head,_,spike,_⟩ := ready
  rintro Δ view c ⟨U,V,x,y,uv,ax,by',gap⟩
  have blind := view.2.1 U V uv
  have xo := am_congr w ax (hk_start w idx head spike blind.1.1) am_refl am_refl
  have yo := am_congr w by' (hk_start w idx head spike blind.2.1.1) am_refl am_refl
  have zero : HNGap Q e o o o o :=
    ⟨o,o,ap_zero w e,ap_zero w e,((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1⟩
  exact hn_gap_same w gap zero xo yo

/-- The midpoint has blank difference because the two observers
    agree on the initial test. -/
theorem hn_mid_zero (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HMProbe Q e o I F R ν N) :
    HNZero Q o (HNView Q e o I F R N) (HNInput Q e o ν) := by
  rintro Δ view c ⟨U,V,x,y,uv,ax,by',gap⟩
  exact hn_gap_zero w gap (hn_midpoint w idx seed (view.2.1 U V uv) ax by')

/-- Use the same two trials at all positions. The first response and
    the twice advanced input give the incoming reverse coefficient.
    The final response gives the other reverse coefficient. -/
theorem hn_scene (w : rw_marked Q e o f M D P) (ready : HKReady Q e o I F ι A)
    (dual : HNDual Q e o ι F A C) (ports : HNPorts Q e o I ι C)
    (seed : HOSpace Q e o F (A o o) N) :
    ∃ H J, HNChart Q e o I (HNView Q e o I F (A o o) N) (HNTwice Q e o F (A o o))
      A C (HNInput Q e o) (HNOutput Q e o F (A o o)) H (fun _ x => x = o) J := by
  have idx := ready.1
  have hi := ready.2.1
  have total := hk_total w ready
  obtain ⟨p,j,rp,hj,ends⟩ := ports
  refine ⟨HNPlus Q (HNTimes Q e o p (HNOutput Q e o F (A o o) ι))
      (HNNext (HNTwice Q e o F (A o o)) (HNInput Q e o ι)),
    HNOutput Q e o F (A o o) j,
    fun i _ => ⟨hn_input_has w i,hn_output_has w idx total seed i⟩,
    ?_,fun _ _ => ⟨o,rfl⟩,hn_output_has w idx total seed j,?_⟩
  · refine hn_plus w (hn_times w rp (hn_output_has w idx total seed ι)) ?_
    intro Δ view
    exact hn_input_has w ι _ (hn_forward w idx total seed (hn_forward w idx total seed view))
  intro Δ view
  obtain ⟨U,V,uv⟩ := view.1
  have blind := view.2.1 U V uv
  obtain ⟨B₀,C₀,t,k,φ,ρ,χ,ub,bc,one,rev,low,mid,top⟩ := hn_sample w ready dual blind.1
  obtain ⟨B₁,C₁,t',k',ψ,σ,θ,vb,bc',two,rev',low',mid',top'⟩ := hn_sample w ready dual blind.2.1
  have first : HNForward Q e o F (A o o) Δ B₀ B₁ := ⟨U,V,uv,ub,vb⟩
  have second : HNTwice Q e o F (A o o) Δ C₀ C₁ := ⟨B₀,B₁,first,bc,bc'⟩
  have advanced := hn_forward w idx total seed (hn_forward w idx total seed view)
  have out := fun i h => hn_output_at w idx total seed view first h (mid i h) (mid' i h)
  have later := fun i h => hn_input_at w advanced second h (top i h) (top' i h)
  obtain ⟨⟨a,pa,ac⟩,last⟩ := ends t k ρ χ rev
  obtain ⟨⟨b,pb,bc''⟩,last'⟩ := ends t' k' σ θ rev'
  refine ⟨o,o,t,k,o,o,t',k',φ,ρ,χ,ψ,σ,θ,one,rev,two,rev',
    fun i h => ⟨hn_input_at w view uv h (low i h) (low' i h),out i h,later i h⟩,?_,?_,?_⟩
  · rintro c ⟨m,d,⟨r,reading,pr⟩,next,md⟩
    obtain ⟨g,gap⟩ := hn_gap w t t'
    obtain ⟨n,pn,nd⟩ := hn_gap_sum w pa pb ac bc'' (out ι hi r reading) (later ι hi d next) gap
    have nm := am_congr w pn pr am_refl am_refl
    have gc := (an_group w).single ((ag_rows w nm am_refl am_refl).mp nd) md
    obtain ⟨u,v,tu,tv,vg⟩ := gap
    exact ⟨u,v,tu,tv,(ag_rows w am_refl gc am_refl).mp vg⟩
  · intro c hc
    subst c
    exact ⟨o,o,ap_zero w e,ap_zero w e,((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1⟩
  exact fun c reading => hn_gap_move w (out j hj c reading) last last'

#print axioms hn_start_zero
#print axioms hn_mid_zero
#print axioms hn_scene
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
