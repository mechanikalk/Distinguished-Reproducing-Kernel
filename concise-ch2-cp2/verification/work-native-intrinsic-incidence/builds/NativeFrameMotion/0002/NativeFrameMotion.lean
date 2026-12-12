import NativeDiagramReflection
import NativeFrameCoordinates
import NativeDiagramContact

/-! Incidence identifies an ordered frame. Its grid determines the complete
quarter turn, including its action away from the marked axes. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane NativeCompletedScalarAlgebra NativeSelection
open NativeRelationSelection (orthogonal)
open NativeIncidenceClaims (holds valid reverse_iff exact_closure)
variable {X : Type} {Q : X → X → Prop} {e f : Vec 2}

theorem turn_xy (C : ChartMap Q) (a b : Scalar) (y : X) :
    Turn Q C.E C.F (C.xy a b) y ↔ y=C.xy b (-a) := by
  constructor
  · rintro ⟨p,q,r,hx,hr,hy⟩
    obtain ⟨rfl,rfl⟩ := (C.grid_xy _ _ _ _).mp hx
    obtain rfl := (C.opposite _ _).mp hr
    exact (C.grid _ _ _).mp hy
  · intro he
    exact ⟨_,_,_,(C.grid _ _ _).mpr rfl,(C.opposite _ _).mpr rfl,(C.grid _ _ _).mpr he⟩

theorem turn_iff (h : Frame orthogonal e f) (x y : Vec 2) :
    Turn orthogonal e f x y ↔ y=generator e f x := by
  obtain ⟨h₁,h₂,h₃⟩ := (frame_iff _ _).mp h
  obtain ⟨C,he,hf,hg⟩ := coordinates h₁ h₂ h₃
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  rw [hg]
  exact he ▸ hf ▸ turn_xy C a b y

theorem unique_motion (h : Frame orthogonal e f) :
    Presents orthogonal e f (generator e f) ∧
    ∀ g, Presents orthogonal e f g → ∀ x, g x=generator e f x :=
  ⟨⟨h,turn_iff h⟩,fun _ hg x => (turn_iff h x _).mp ((hg.2 x _).mpr rfl)⟩

theorem frame_admits (h : Frame orthogonal e f) : Joint e f :=
  let p := (frame_iff _ _).mp h
  frame_joint p.1 p.2.1 p.2.2

/-- Reverse replay begins with the derived joint property and the same
incidence relation. It needs no candidate truth values. -/
theorem frame_laws (h : Frame orthogonal e f) (i : Nat) (hi : i<30) :
    holds e f orthogonal i :=
  (exact_closure .reverse i).mp (List.mem_range.mpr hi) _ (valid _ _ _)
    ((reverse_iff _ _ _).mpr ⟨frame_admits h,rfl⟩)

theorem frame_image (h : Frame orthogonal e f) : generator e f e=smul (-1) f := by
  obtain ⟨he,_,ho⟩ := (frame_iff _ _).mp h
  have hs : overlap f e=0 := (NativeReturnObservations.overlap_star e f).symm.trans
    ((congrArg star ho).trans star_zero)
  funext i
  rw [generator,he,ho,pairTrace_eq,ho,hs]
  unfold smul
  grind only

/-- Determine contact directly before using any rule in the table. -/
theorem frame_contact (h : Frame orthogonal e f) : Contact orthogonal (generator e f) e := by
  obtain ⟨_,hf,ho⟩ := (frame_iff _ _).mp h
  apply (contact_iff _ _).mpr
  intro t
  unfold orthogonal
  rw [NativeIncidence.line_overlap,frame_image h,overlap_scale,overlap_smul_left,
    hf,← NativeReturnObservations.overlap_star e f,ho,star_zero,star_neg,star_one]
  grind only

theorem frame_exists : Frame orthogonal anchor (transverse 1) := by
  apply (frame_iff _ _).mpr
  rw [overlap_two,overlap_two,overlap_two]
  change 1*star 1+0*star 0=(1 : Scalar) ∧ 0*star 0+1*star 1=(1 : Scalar) ∧
    1*star 0+0*star 1=(0 : Scalar)
  rw [star_zero,star_one]
  constructor
  · grind only
  · constructor <;> grind only

/-- The inverse is three repetitions of the graph, and the graph
preserves all compact incidences. -/
theorem motion_laws (h : Frame orthogonal e f) (x y : Vec 2) :
    let g := generator e f
    (orthogonal (g x) (g y) ↔ orthogonal x y) ∧ g (g x)=smul (-1) x ∧
      g (g (g (g x)))=x ∧ (Turn orthogonal e f y x ↔ y=g (g (g x))) := by
  let g := generator e f
  have hq : ∀ z, g (g z)=smul (-1) z := frame_laws h 21 (by decide)
  have hr (z) : g (g (g (g z)))=z := by
    rw [hq,hq]
    funext i
    unfold smul
    grind only
  refine ⟨frame_laws h 17 (by decide) x y,hq x,hr x,?_⟩
  rw [turn_iff h]
  change x=g y ↔ y=g (g (g x))
  exact ⟨fun he => he.symm ▸ (hr y).symm,fun he => he.symm ▸ (hr x).symm⟩

#print axioms turn_iff
#print axioms frame_laws
end Concise.NativeIncidenceDiagram
