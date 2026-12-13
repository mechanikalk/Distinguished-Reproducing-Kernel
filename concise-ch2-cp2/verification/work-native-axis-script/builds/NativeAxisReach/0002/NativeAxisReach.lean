import NativeAxisTests
import NativeAxisMoves

/-! Interpret a symbol by the existence of a run reaching it. Scripts,
programs and intermediate states are single points. Enlarging a state
preserves every enabled move, so scripts for individual symbols can
be joined into one witness for the whole request. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b r u t k l : X}

def Reached (Q : X → X → Prop) (e f t x a : X) :=
  ∃ k z, Run Q e f t x k z ∧ Hit Q e f a z

def Extends (Q : X → X → Prop) (e f x y : X) :=
  ∀ a, Hit Q e f a x → Hit Q e f a y

theorem Ready.weaken (g : Ready Q e f x a) (more : Extends Q e f x y) : Ready Q e f y a :=
  fun P empty push => g P empty (fun _ _ _ c hit tail => push _ _ _ c (more _ hit) tail)

variable (h : Three Q e f i)
include h

theorem Run.preserves (g : Run Q e f t x k y) {V : X → Prop}
    (valid : Models Q e f V t) (inputs : Holds Q e f V x) : Holds Q e f V y := by
  refine g (fun u _ => Holds Q e f V u → Holds Q e f V y) (fun _ _ => id) ?_ inputs
  intro _ _ _ _ r a b z _ loc row ready out ih prev
  apply ih
  intro v hit
  rcases (hit_cell h out).mp hit with rfl|old
  · exact valid r a _ (locate_hit h loc) row (ready_holds h ready prev)
  · exact prev _ old

theorem sound (ok : Accept Q e f t x y k) : Entails Q e f t x y := by
  obtain ⟨_,g,ready⟩ := ok
  exact fun _ valid inputs => ready_holds h ready (g.preserves h valid inputs)

theorem Run.extends (g : Run Q e f t x k y) (mx : Mark Q e f x) :
    Mark Q e f y ∧ Extends Q e f x y := by
  refine g (fun u _ => Mark Q e f u → Mark Q e f y ∧ Extends Q e f u y)
    (fun _ _ m => ⟨m,fun _ hit => hit⟩) ?_ mx
  intro _ _ _ _ _ _ _ _ _ _ _ _ out ih _
  obtain ⟨my,keep⟩ := ih (out.mark h)
  exact ⟨my,fun _ hit => keep _ ((hit_cell h out).mpr (.inr hit))⟩

theorem Run.join (g : Run Q e f t x k y) (later : Run Q e f t y l z) :
    ∃ s, Run Q e f t x s z := by
  refine g (fun u _ => ∃ s, Run Q e f t u s z) (fun _ _ => ⟨_,later⟩) ?_
  rintro _ _ _ _ _ _ _ _ key loc row ready out ⟨_,tail⟩
  obtain ⟨_,new⟩ := cell_exists h key.1 (Word.mark tail.tape h)
  exact ⟨_,Run.step new loc row ready out tail⟩

theorem Run.weaken (g : Run Q e f t x k y) (mu : Mark Q e f u) (more : Extends Q e f x u) :
    ∃ w, Run Q e f t u k w ∧ Extends Q e f y w := by
  refine g (fun v j => ∀ d, Mark Q e f d → Extends Q e f v d →
    ∃ w, Run Q e f t d j w ∧ Extends Q e f y w)
    (fun _ ho _ _ inc => ⟨_,Run.stop ho,inc⟩) ?_ u mu more
  intro _ _ _ _ _ _ _ z key loc row ready out ih _ md inc
  obtain ⟨w,next⟩ := cell_exists h out.1 md
  have keep : Extends Q e f z w := by
    intro a hit
    apply (hit_cell h next).mpr
    exact ((hit_cell h out).mp hit).imp id (inc a)
  obtain ⟨_,tail,final⟩ := ih w (next.mark h) keep
  exact ⟨_,Run.step key loc row (ready.weaken inc) next tail,final⟩

theorem gather (mx : Mark Q e f x) (targets : Tape Q e f y)
    (all : Holds Q e f (Reached Q e f t x) y) :
    ∃ k z, Run Q e f t x k z ∧ Extends Q e f y z := by
  refine targets (fun w => Holds Q e f (Reached Q e f t x) w →
    ∃ k z, Run Q e f t x k z ∧ Extends Q e f w z) ?_ ?_ all
  · exact fun _ ho _ => ⟨_,_,Run.stop ho,fun _ g => False.elim (hit_empty h ho g)⟩
  · intro a b w _ ih cell valid
    obtain ⟨_,_,one,hit⟩ := valid a ((hit_cell h cell).mpr (.inl rfl))
    obtain ⟨_,_,prev,old⟩ := ih (fun _ g => valid _ ((hit_cell h cell).mpr (.inr g)))
    obtain ⟨m,inc⟩ := prev.extends h mx
    obtain ⟨_,more,next⟩ := one.weaken h m inc
    obtain ⟨_,total⟩ := prev.join h more
    refine ⟨_,_,total,fun _ g => ?_⟩
    rcases (hit_cell h cell).mp g with rfl|later
    · exact next _ hit
    · exact (more.extends h m).2 _ (old _ later)

theorem Manual.premises (m : Manual Q e f t) (hr : Hit Q e f r t)
    (row : Cell Q e f a b r) : Tape Q e f a := by
  have inst : Instruction Q e f r := by
    refine m (fun w => Hit Q e f r w → Instruction Q e f r)
      (fun _ ho g => False.elim (hit_empty h ho g)) ?_ hr
    intro _ _ _ head tail c g
    exact ((hit_cell h c).mp g).elim (fun eq => eq.symm ▸ head) tail
  obtain ⟨_,_,tape,c⟩ := inst
  exact (cell_injective h c row).1 ▸ tape

theorem reached_closed (m : Manual Q e f t) (mx : Mark Q e f x) :
    Models Q e f (Reached Q e f t x) t := by
  intro r a b hr row inputs
  have tape := m.premises h hr row
  obtain ⟨_,z,prev,all⟩ := gather h mx tape inputs
  obtain ⟨k,mk,loc⟩ := hit_locate h hr
  obtain ⟨o,ho⟩ := h.ground.2.reflection.origin
  obtain ⟨_,key⟩ := cell_exists h mk (Mark.zero ho)
  obtain ⟨_,out⟩ := cell_exists h row.2.1 (prev.extends h mx).1
  have last := Run.step key loc row ((ready_iff h tape).mpr all) out (Run.stop ho)
  obtain ⟨_,total⟩ := prev.join h last
  exact ⟨_,_,total,(hit_cell h out).mpr (.inl rfl)⟩

theorem complete (m : Manual Q e f t) (mx : Mark Q e f x) (targets : Tape Q e f y)
    (g : Entails Q e f t x y) : ∃ k, Accept Q e f t x y k := by
  obtain ⟨_,ho⟩ := h.ground.2.reflection.origin
  have all := g _ (reached_closed h m mx) (fun _ hit => ⟨_,_,Run.stop ho,hit⟩)
  obtain ⟨k,z,run,inc⟩ := gather h mx targets all
  exact ⟨k,z,run,(ready_iff h targets).mpr inc⟩

theorem intrinsic (m : Manual Q e f t) (a : Tape Q e f x) (b : Tape Q e f y) :
    (∃ k, Accept Q e f t x y k) ↔ Entails Q e f t x y :=
  ⟨fun ⟨_,ok⟩ => sound h ok,complete h m (Word.mark a h) b⟩

#print axioms Reached
#print axioms Extends
#print axioms Ready.weaken
#print axioms Run.preserves
#print axioms sound
#print axioms Run.extends
#print axioms Run.join
#print axioms Run.weaken
#print axioms gather
#print axioms Manual.premises
#print axioms reached_closed
#print axioms complete
#print axioms intrinsic
end Concise.NativeIncidenceDiagram.LocalBook.Axis
