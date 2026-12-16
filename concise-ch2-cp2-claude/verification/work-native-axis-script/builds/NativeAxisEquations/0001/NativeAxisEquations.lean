import NativeAxisFixed
import NativeAxisMoves

/-! Simultaneous equations for the point checker. Each recursive
branch descends through a cell. The equations force every positive
judgment to have a marked argument in the position that decreases.
All five relations are compared on the entire carrier. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Plus)
variable {X : Type} {Q : X → X → Prop} {e f i x y t k s a : X}

structure Machine (X : Type) where
  hit : X → X → Prop
  ready : X → X → Prop
  locate : X → X → X → Prop
  run : X → X → X → X → Prop
  accept : X → X → X → X → Prop

namespace Machine
structure System (Q : X → X → Prop) (e f : X) (M : Machine X) : Prop where
  hit : ∀ x t, M.hit x t ↔ ∃ a b, Cell Q e f a b t ∧ (EqualSignal Q e f x a e ∨ M.hit x b)
  ready : ∀ x t, M.ready x t ↔ Origin Q t ∨ ∃ a b, Cell Q e f a b t ∧ M.hit a x ∧ M.ready x b
  locate : ∀ t k a, M.locate t k a ↔
    (∃ b, Cell Q e f a b t ∧ Origin Q k) ∨
    ∃ c b j, Cell Q e f c b t ∧ Plus Q e f j e k ∧ M.locate b j a
  run : ∀ t x s y, M.run t x s y ↔
    (Origin Q s ∧ x=y) ∨
    ∃ k l r a b z, Cell Q e f k l s ∧ M.locate t k r ∧ Cell Q e f a b r ∧
      M.ready x a ∧ Cell Q e f b x z ∧ M.run t z l y
  accept : ∀ t x y s, M.accept t x y s ↔ ∃ z, M.run t x s z ∧ M.ready z y

structure Agrees (M N : Machine X) : Prop where
  hit : ∀ x t, M.hit x t ↔ N.hit x t
  ready : ∀ x t, M.ready x t ↔ N.ready x t
  locate : ∀ t k a, M.locate t k a ↔ N.locate t k a
  run : ∀ t x s y, M.run t x s y ↔ N.run t x s y
  accept : ∀ t x y s, M.accept t x y s ↔ N.accept t x y s

def canonical (Q : X → X → Prop) (e f : X) : Machine X :=
  ⟨Hit Q e f,Ready Q e f,Locate Q e f,Run Q e f,Accept Q e f⟩

private theorem hit_equation :
    Hit Q e f x t ↔ ∃ a b, Cell Q e f a b t ∧ (EqualSignal Q e f x a e ∨ Hit Q e f x b) := by
  constructor
  · intro g
    let F := fun t => ∃ a b, Cell Q e f a b t ∧ (EqualSignal Q e f x a e ∨ Hit Q e f x b)
    refine (g (fun t => Hit Q e f x t ∧ F t) ?_ ?_).2
    · exact fun _ _ _ c eq => ⟨fun _ first _ => first _ _ _ c eq,_,_,c,.inl eq⟩
    · exact fun _ _ _ c prev =>
        ⟨fun P first next => next _ _ _ c (prev.1 P first next),_,_,c,.inr prev.1⟩
  · rintro ⟨_,_,c,eq|prev⟩
    · exact fun _ first _ => first _ _ _ c eq
    · exact fun P first next => next _ _ _ c (prev P first next)

private theorem ready_equation :
    Ready Q e f x t ↔ Origin Q t ∨ ∃ a b, Cell Q e f a b t ∧ Hit Q e f a x ∧ Ready Q e f x b := by
  constructor
  · intro g
    let F := fun t => Origin Q t ∨ ∃ a b, Cell Q e f a b t ∧ Hit Q e f a x ∧ Ready Q e f x b
    refine (g (fun t => Ready Q e f x t ∧ F t) ?_ ?_).2
    · exact fun _ ho => ⟨fun _ base _ => base _ ho,.inl ho⟩
    · exact fun _ _ _ c hit prev => ⟨fun P base next => next _ _ _ c hit (prev.1 P base next),
        .inr ⟨_,_,c,hit,prev.1⟩⟩
  · rintro (ho|⟨_,_,c,hit,prev⟩)
    · exact fun _ base _ => base _ ho
    · exact fun P base next => next _ _ _ c hit (prev P base next)

private theorem locate_equation :
    Locate Q e f t k a ↔ (∃ b, Cell Q e f a b t ∧ Origin Q k) ∨
    ∃ c b j, Cell Q e f c b t ∧ Plus Q e f j e k ∧ Locate Q e f b j a := by
  constructor
  · intro g
    let F := fun t k => (∃ b, Cell Q e f a b t ∧ Origin Q k) ∨
      ∃ c b j, Cell Q e f c b t ∧ Plus Q e f j e k ∧ Locate Q e f b j a
    refine (g (fun t k => Locate Q e f t k a ∧ F t k) ?_ ?_).2
    · exact fun _ _ _ c ho => ⟨fun _ base _ => base _ _ _ c ho,.inl ⟨_,c,ho⟩⟩
    · exact fun _ _ _ _ _ c inc prev =>
        ⟨fun P base next => next _ _ _ _ _ c inc (prev.1 P base next),.inr ⟨_,_,_,c,inc,prev.1⟩⟩
  · rintro (⟨_,c,ho⟩|⟨_,_,_,c,inc,prev⟩)
    · exact fun _ base _ => base _ _ _ c ho
    · exact fun P base next => next _ _ _ _ _ c inc (prev P base next)

theorem canonical_system (Q : X → X → Prop) (e f : X) : System Q e f (canonical Q e f) := by
  refine ⟨fun _ _ => hit_equation,fun _ _ => ready_equation,fun _ _ _ => locate_equation,
    ?_,fun _ _ _ _ => Iff.rfl⟩
  intro t x s y
  refine ⟨Run.cases,?_⟩
  rintro (⟨ho,rfl⟩|⟨_,_,_,_,_,_,c,loc,row,ok,out,tail⟩)
  · exact Run.stop ho
  · exact Run.step c loc row ok out tail

variable {M N : Machine X} (h : Three Q e f i) (u : System Q e f M) (v : System Q e f N)
include h u v

theorem transfer_hit (g : M.hit x t) : N.hit x t := by
  obtain ⟨_,_,c,_⟩ := (u.hit _ _).mp g
  refine (c.mark h).strong h (fun t => M.hit x t → N.hit x t) ?_ g
  intro t _ ih w
  obtain ⟨_,_,cell,rest⟩ := (u.hit _ _).mp w
  exact (v.hit _ _).mpr ⟨_,_,cell,rest.imp id (ih _ cell.2.1 (cell.increases h).2)⟩

theorem transfer_ready (g : M.ready x t) : N.ready x t := by
  have m : Mark Q e f t := by
    rcases (u.ready _ _).mp g with ho|⟨_,_,c,_⟩
    · exact Mark.zero ho
    · exact c.mark h
  refine m.strong h (fun t => M.ready x t → N.ready x t) ?_ g
  intro t _ ih w
  apply (v.ready _ _).mpr
  rcases (u.ready _ _).mp w with ho|⟨_,_,c,hit,prev⟩
  · exact .inl ho
  · exact .inr ⟨_,_,c,transfer_hit h u v hit,ih _ c.2.1 (c.increases h).2 prev⟩

theorem transfer_locate (g : M.locate t k a) : N.locate t k a := by
  have m : Mark Q e f t := by
    rcases (u.locate _ _ _).mp g with ⟨_,c,_⟩|⟨_,_,_,c,_⟩ <;> exact c.mark h
  refine m.strong h (fun t => ∀ k, M.locate t k a → N.locate t k a) ?_ k g
  intro t _ ih k w
  apply (v.locate _ _ _).mpr
  rcases (u.locate _ _ _).mp w with base|⟨_,_,_,c,inc,prev⟩
  · exact .inl base
  · exact .inr ⟨_,_,_,c,inc,ih _ c.2.1 (c.increases h).2 _ prev⟩

theorem transfer_run (g : M.run t x s y) : N.run t x s y := by
  have m : Mark Q e f s := by
    rcases (u.run _ _ _ _).mp g with ⟨ho,_⟩|⟨_,_,_,_,_,_,c,_⟩
    · exact Mark.zero ho
    · exact c.mark h
  refine m.strong h (fun s => ∀ x, M.run t x s y → N.run t x s y) ?_ x g
  intro s _ ih x w
  apply (v.run _ _ _ _).mpr
  rcases (u.run _ _ _ _).mp w with base|⟨_,_,_,_,_,_,c,loc,row,ok,out,tail⟩
  · exact .inl base
  · exact .inr ⟨_,_,_,_,_,_,c,transfer_locate h u v loc,row,transfer_ready h u v ok,out,
      ih _ c.2.1 (c.increases h).2 _ tail⟩

theorem transfer_accept (g : M.accept t x y s) : N.accept t x y s := by
  obtain ⟨_,run,ok⟩ := (u.accept _ _ _ _).mp g
  exact (v.accept _ _ _ _).mpr ⟨_,transfer_run h u v run,transfer_ready h u v ok⟩

theorem unique : Agrees M N :=
  ⟨fun _ _ => ⟨transfer_hit h u v,transfer_hit h v u⟩,
    fun _ _ => ⟨transfer_ready h u v,transfer_ready h v u⟩,
    fun _ _ _ => ⟨transfer_locate h u v,transfer_locate h v u⟩,
    fun _ _ _ _ => ⟨transfer_run h u v,transfer_run h v u⟩,
    fun _ _ _ _ => ⟨transfer_accept h u v,transfer_accept h v u⟩⟩

omit u v in
theorem fixed : ∃ M, System Q e f M ∧ ∀ N, System Q e f N → Agrees N M :=
  ⟨_,canonical_system Q e f,fun _ w => unique h w (canonical_system Q e f)⟩

#print axioms Machine
#print axioms System
#print axioms Agrees
#print axioms canonical
#print axioms hit_equation
#print axioms ready_equation
#print axioms locate_equation
#print axioms canonical_system
#print axioms transfer_hit
#print axioms transfer_ready
#print axioms transfer_locate
#print axioms transfer_run
#print axioms transfer_accept
#print axioms unique
#print axioms fixed
end Machine
end Concise.NativeIncidenceDiagram.LocalBook.Axis
