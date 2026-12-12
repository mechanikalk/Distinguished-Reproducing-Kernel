import NativeStepJoint

/-! Classify the marked solutions themselves, not just their two truth
assignments. The same relabeling also intertwines consecutive observed
operations with matched signs. The signs are parameters of this result. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.TransferBook
open NativeIncidencePlane (ChartMap)
open NativeRelationSelection (orthogonal)
open NativeCauchyScalars (imag)
open NativeSelection (vec_ext)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
  {e f i : X} {a b c : Y} {s t : Bool}

/-- No points, relation, marks or nonempty valuation are arguments. -/
theorem exists_joint : ∃ (X : Type) (Q : X → X → Prop) (e f i : X), Joint Q e f i := by
  let C : ChartMap (@orthogonal 2) := {
    atPoint := id
    onto v := ⟨v 0,v 1,vec_ext _ _ rfl rfl⟩
    inj h := h
    incidence _ _ := Iff.rfl }
  exact ⟨_,_,C.E,C.F,C.axisPoint imag,joint_chart.mpr ⟨C,rfl,rfl,rfl⟩⟩

theorem Joint.rigid (h : Joint Q e f i) (g : Joint R a b c) :
    ∃ r : Relabel Q R, r.send e=a ∧ r.send f=b ∧ r.send i=c ∧
      ∀ u : Relabel Q R, u.send e=a → u.send f=b → u.send i=c → u.send=r.send := by
  obtain ⟨C,rfl,rfl,rfl⟩ := joint_chart.mp h
  obtain ⟨D,rfl,rfl,rfl⟩ := joint_chart.mp g
  obtain ⟨r,v,he,hf,_,_,hr,_,hne,allMaps⟩ := two_marked_relabels C D
  have hi : r.send (C.axisPoint imag)=D.axisPoint imag := hr imag 0
  refine ⟨r,he,hf,hi,fun u a b c => ?_⟩
  exact (allMaps u a b).resolve_right (fun eq => hne (hi.trans ((eq ▸ c).symm)))

def Observes (Q : X → X → Prop) (e f : X) (s t : Bool) (k j : X → X → X) :=
  SharedEdge k j ∧ ∃ d g, Turn Q e f e d ∧ Turn Q e f f g ∧
    OpenReadout Q e f s k ∧ OpenReadout Q d g t j

theorem Observes.joint {k j : X → X → X} (h : Observes Q e f s t k j) :
    JointSecants Q e f k j := by
  obtain ⟨he,d,g,u,v,hk,hj⟩ := h
  exact ⟨he,d,g,s,t,u,v,hk,hj⟩

theorem Joint.observations (h : Joint Q e f i) (s t : Bool) :
    ∃ k j, Observes Q e f s t k j ∧ Incidence k=Q ∧ Incidence j=Q ∧
      (Negative k ↔ s=false) ∧ (Negative j ↔ t=false) := by
  obtain ⟨C,rfl,rfl,rfl⟩ := joint_chart.mp h
  have l := asRelabel C
  have hf := chart_frame C
  obtain ⟨r,hr⟩ := rotation_of_frame l hf
  have ha := (hr.1.2 C.E _).mpr rfl
  have hg := (hr.1.2 C.F _).mpr rfl
  have hf' := moved_frame l hf ha hg
  obtain ⟨D,he,hf''⟩ := chart_of_frame l hf'
  rw [← he] at ha
  rw [← hf''] at hg
  have hm := moved_frame l hf ha hg
  obtain ⟨k,hk⟩ := readout_of_frame l hf s
  obtain ⟨j,hj⟩ := readout_of_frame l hm t
  have u := (secant_readout_iff l hf s k).mpr (fun x y => (hk.1 x y _).mpr rfl)
  have v := (secant_readout_iff l hm t j).mpr (fun x y => (hj.1 x y _).mpr rfl)
  have shared := ((joint_secants_iff C k j).mpr ⟨_,_,_,_,ha,hg,u,v⟩).1
  exact ⟨k,j,⟨shared,_,_,ha,hg,u.openReadout C,v.openReadout D⟩,
    u.incidence l hf,v.incidence l hm,negative_iff l hf hk,negative_iff l hm hj⟩

private theorem carry_volume {k : X → X → X} {v : Y → Y → Y}
    (r : Relabel Q R) (l : Relabel (@orthogonal 2) Q) (m : Relabel (@orthogonal 2) R)
    (h : Frame Q e f) (g : Frame R a b) (he : r.send e=a) (hf : r.send f=b)
    (hk : SecantReadout Q e f s k) (hv : SecantReadout R a b s v) (x y : X) :
    r.send (k x y)=v (r.send x) (r.send y) := by
  have hr := (r.signedVolume e f s x y _).mp ((secant_readout_iff l h s k).mp hk x y)
  rw [he,hf] at hr
  have hz := (secant_readout_iff m g s v).mp hv (r.send x) (r.send y)
  obtain ⟨D,rfl,rfl⟩ := chart_of_frame m g
  obtain ⟨p,q,hx⟩ := D.exists_xy (r.send x)
  obtain ⟨u,w,hy⟩ := D.exists_xy (r.send y)
  rw [← hx,← hy] at hr hz ⊢
  exact ((volume_secant D _ _ _ _ _ _).mp hr).trans ((volume_secant D _ _ _ _ _ _).mp hz).symm

theorem Joint.intertwines (h : Joint Q e f i) (g : Joint R a b c)
    (r : Relabel Q R) (he : r.send e=a) (hf : r.send f=b)
    {k j : X → X → X} {v w : Y → Y → Y}
    (u : Observes Q e f s t k j) (z : Observes R a b s t v w) (x y : X) :
    r.send (k x y)=v (r.send x) (r.send y) ∧ r.send (j x y)=w (r.send x) (r.send y) := by
  obtain ⟨C,rfl,rfl,rfl⟩ := joint_chart.mp h
  obtain ⟨D,rfl,rfl,rfl⟩ := joint_chart.mp g
  obtain ⟨⟨_,_,hk,hj⟩,p,q,hp,hq,uk,uj⟩ := u
  obtain ⟨⟨_,_,hv,hw⟩,d,b,hd,hb,zv,zw⟩ := z
  have l := asRelabel C
  have m := asRelabel D
  have a := chart_frame C
  have f := chart_frame D
  have ha := moved_frame l a hp hq
  have hg := moved_frame m f hd hb
  obtain ⟨A,rfl,rfl⟩ := chart_of_frame l ha
  obtain ⟨B,rfl,rfl⟩ := chart_of_frame m hg
  obtain ⟨ρ,hρ⟩ := rotation_of_frame m f
  have h₁ := (r.turn _ _ _ _).mp hp
  have h₂ := (r.turn _ _ _ _).mp hq
  rw [he,hf] at h₁ h₂
  have de := ((hρ.1.2 _ _).mp h₁).trans ((hρ.1.2 _ _).mp hd).symm
  have df := ((hρ.1.2 _ _).mp h₂).trans ((hρ.1.2 _ _).mp hb).symm
  exact ⟨carry_volume r l m a f he hf (uk.complete C hk) (zv.complete D hv) x y,
    carry_volume r l m ha hg de df (uj.complete A hj) (zw.complete B hw) x y⟩

theorem Joint.unique_pair (h : Joint Q e f i) (s t : Bool) :
    ∃ k j, Observes Q e f s t k j ∧ Incidence k=Q ∧ Incidence j=Q ∧
      (Negative k ↔ s=false) ∧ (Negative j ↔ t=false) ∧
      ∀ v w, Observes Q e f s t v w → v=k ∧ w=j := by
  obtain ⟨k,j,hk,ha,hg,hs,ht⟩ := h.observations s t
  refine ⟨_,_,hk,ha,hg,hs,ht,fun v w hv => ?_⟩
  have eq := h.intertwines h (identityRelabel Q) rfl rfl hv hk
  exact ⟨funext fun x => funext fun y => (eq x y).1,funext fun x => funext fun y => (eq x y).2⟩

#print axioms exists_joint
#print axioms Joint.rigid
#print axioms Joint.observations
#print axioms Joint.intertwines
#print axioms Joint.unique_pair
end Concise.NativeIncidenceDiagram.TransferBook
