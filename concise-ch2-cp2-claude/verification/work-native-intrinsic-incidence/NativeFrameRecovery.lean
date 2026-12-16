import NativeFrameMotion

/-! Recovery of all presenting pairs. The second axis is fixed by one
image of the first axis. The original second vector may differ from that
axis by an arbitrary real multiple of the first. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeCompletedScalarAlgebra NativeSelection
open NativeReturnObservations (overlap_star anchor_response)
open NativeRelationSelection (Relation orthogonal returned Stable)
open NativeIncidenceClaims (holds valid exact_closure)
variable {u v f : Vec 2}

theorem second_of_turn {y : Vec 2} (h : Frame orthogonal u f)
    (ht : Turn orthogonal u f u y) : f=smul (-1) y := by
  rw [(turn_iff h _ _).mp ht,frame_image h]
  funext i
  unfold smul
  grind only

theorem second_unique {y k : Vec 2} (h : Frame orthogonal u f) (j : Frame orthogonal u k)
    (ht : Turn orthogonal u f u y) (jt : Turn orthogonal u k u y) : f=k :=
  (second_of_turn h ht).trans (second_of_turn j jt).symm

private theorem real_shift (u v : Vec 2) (hu : overlap u u=1) (ht : pairTrace u v=0) :
    ∃ c : Scalar, star c=c ∧ ∀ i, v i=smul (-1) (generator u v u) i+c*u i := by
  refine ⟨overlap u v,?_,?_⟩
  · rw [overlap_star]
    rw [pairTrace_eq] at ht
    grind only
  · intro i
    rw [smul,generator,ht,hu]
    grind only

private theorem shifted_generator {u v f : Vec 2} {c : Scalar} (hc : star c=c)
    (hv : ∀ i, v i=f i+c*u i) (x : Vec 2) : generator u v x=generator u f x := by
  have ha (y : Vec 2) : overlap y v=overlap y f+c*overlap y u := by
    rw [overlap_two,overlap_two,overlap_two,hv,hv,star_add,star_add,
      star_mul,star_mul,hc]
    grind only
  have hb : overlap v u=overlap f u+c*overlap u u := by
    rw [← overlap_star u v,ha,star_add,star_mul,hc,overlap_star,overlap_star]
  funext i
  rw [generator,generator,pairTrace_eq,pairTrace_eq,ha,ha,hb,hv]
  grind only

private theorem balanced_of_turn (h : Frame orthogonal u f)
    (t : Turn orthogonal u f u (generator u v u)) : pairTrace u v=0 := by
  have he := ((turn_iff h _ _).mp t).trans (frame_image h)
  obtain ⟨hu,_,ho⟩ := (frame_iff _ _).mp h
  have hz := anchor_response u v
  rw [he,overlap_smul_left,← overlap_star u f,ho,star_zero,hu] at hz
  exact ((mul_eq_zero_iff 2 (pairTrace u v)).mp (by grind only)).resolve_left
    NativeCauchyScalars.two_ne_zero

theorem turn_pairs_iff (h : Frame orthogonal u f) (v : Vec 2) :
    (∀ x, Turn orthogonal u f x (generator u v x)) ↔
      ∃ c : Scalar, star c=c ∧ ∀ i, v i=f i+c*u i := by
  constructor
  · intro t
    rw [second_of_turn h (t u)]
    exact real_shift u v ((frame_iff _ _).mp h).1 (balanced_of_turn h (t u))
  · rintro ⟨_,hc,hv⟩ x
    exact (turn_iff h _ _).mpr (shifted_generator hc hv x)

theorem stable_of_turn (h : Frame orthogonal u f)
    (t : ∀ x, Turn orthogonal u f x (generator u v x)) : Stable u v orthogonal := by
  have hg : generator u v=generator u f := funext fun x => (turn_iff h _ _).mp (t x)
  have hc : Contact orthogonal (generator u v) u := hg.symm ▸ frame_contact h
  have hp (x y : Vec 2) : returned u v orthogonal x y ↔ orthogonal x y := by
    unfold returned
    rw [hg]
    exact (motion_laws h x y).1
  exact ⟨⟨hp,(hp _ _).mpr ((contact_point _ _).mp hc)⟩,
    fun x y => hp (generator u v x) (generator u v y)⟩

private theorem recover {P : Relation 2} (h : Stable u v P) : P=orthogonal ∧ Joint u v := by
  have law (i : Nat) (hi : i<30) : holds u v P i :=
    (exact_closure .stable i).mp (List.mem_range.mpr hi) _ (valid _ _ _)
      ((NativeIncidenceClaims.stable_iff _ _ _).mpr h)
  exact ⟨law 22 (by decide),law 27 (by decide)⟩

theorem joint_iff_frame (u v : Vec 2) : Joint u v ↔
    let f := smul (-1) (generator u v u)
    Frame orthogonal u f ∧ ∀ x, Turn orthogonal u f x (generator u v x) := by
  constructor
  · intro h
    obtain ⟨hu,ht,ha⟩ := h true
    have hb := balanced u v ht
    have hi := global_isometry ((admits_iff _ _ _).mp ha).2
    have hf : Frame orthogonal u (smul (-1) (generator u v u)) := by
      refine (frame_iff _ _).mpr ⟨hu,?_,?_⟩
      · rw [overlap_scale,star_neg,star_one,hi,hu]
        grind only
      · rw [← overlap_star,overlap_smul_left,anchor_response,hb,hu]
        exact (congrArg star (show (-1 : Scalar)*(2*0*1)=0 by grind only)).trans star_zero
    exact ⟨hf,(turn_pairs_iff hf v).mpr (real_shift u v hu hb)⟩
  · rintro ⟨hf,t⟩ sign
    let f := smul (-1) (generator u v u)
    have hg : generator u v=generator u f := funext fun x => (turn_iff hf _ _).mp (t x)
    refine ⟨((frame_iff _ _).mp hf).1,?_,(admits_iff _ _ _).mpr ?_⟩
    · rw [trace_formula,balanced_of_turn hf (t u)]
      grind only
    · unfold MapsChart Returns
      rw [hg]
      exact (admits_iff _ _ _).mp (frame_admits hf sign).2.2

theorem stable_iff_frame (u v : Vec 2) (P : Relation 2) : Stable u v P ↔
    let f := smul (-1) (generator u v u)
    P=orthogonal ∧ Frame orthogonal u f ∧ ∀ x, Turn orthogonal u f x (generator u v x) := by
  constructor
  · intro h
    exact ⟨(recover h).1,(joint_iff_frame u v).mp (recover h).2⟩
  · rintro ⟨rfl,hf,t⟩
    exact stable_of_turn hf t

#print axioms second_of_turn
#print axioms turn_pairs_iff
#print axioms joint_iff_frame
#print axioms stable_iff_frame
end Concise.NativeIncidenceDiagram
