import NativeAxisRoot
import NativeAxisSeed

/-! Check the input condition directly on the starting diagram. The
first input points back to a single distinguished mark. Every other
dependency advances by at least one unit step. -/
set_option genInjectivity false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e f i t root : X}
variable {A B T D : X → Prop}

private def Bound (Q : X → X → Prop) (e f root : X) (A B : X → Prop) :=
  ∀ x y, A x → B y → x=root ∨ Earlier Q e f x y

private def Bounded (Q : X → X → Prop) (e f root : X) (T B : X → Prop) :=
  ∀ t y, T t → B y → ∀ x, Hit Q e f x t → x=root ∨ Earlier Q e f x y

private def Checked (Q : X → X → Prop) (e f root : X) (T : X → Prop) :=
  ∀ t, T t → ∀ a b, Entry Q e f t a b → Inputs Q e f root a b

private theorem at_root (unique : ∀ x, A x → x=root) : Bound Q e f root A B :=
  fun x _ hx _ => .inl (unique x hx)

variable (h : Frame Q e f i)
include h

private theorem immediate (point : ExactPoint Q e f A) : Bound Q e f root A (Next Q e f A) := by
  obtain ⟨_,_,_,one⟩ := point
  rintro x y hx ⟨z,hz,inc⟩
  obtain rfl := (one _ hx).trans (one _ hz).symm
  exact .inr (earlier_step h inc)

private theorem later (prev : Bound Q e f root A B) : Bound Q e f root A (Next Q e f B) := by
  rintro x y hx ⟨z,hz,inc⟩
  exact (prev x z hx hz).imp_right (fun lt => lt.trans h (earlier_step h inc))

private theorem stop : Bounded Q e f root (Origin Q) B :=
  fun _ _ ho _ _ hit => False.elim (hit_empty h ho hit)

private theorem input (head : Bound Q e f root A B) (tail : Bounded Q e f root D B) :
    Bounded Q e f root (Join Q e f A D) B := by
  rintro t y ⟨a,b,ha,hb,c⟩ hy x hit
  rcases (hit_cell h c).mp hit with rfl|rest
  · exact head _ _ ha hy
  · exact tail b y hb hy x rest

private theorem done : Checked Q e f root (Origin Q) :=
  fun _ ho _ _ ⟨_,hit,_⟩ => False.elim (hit_empty h ho hit)

private theorem instruction (ins : Bounded Q e f root (Join Q e f A D) B)
    (tail : Checked Q e f root T) :
    Checked Q e f root (Join Q e f (Join Q e f (Join Q e f A D) B) T) := by
  rintro t ⟨r,w,⟨u,v,hu,hv,row⟩,hw,c⟩ a b ⟨z,hit,k⟩
  rcases (hit_cell h c).mp hit with rfl|old
  · obtain ⟨rfl,rfl⟩ := cell_injective h row k
    refine ⟨?_,ins _ _ hu hv⟩
    obtain ⟨_,_,_,_,cell⟩ := hu
    exact ⟨_,(hit_cell h cell).mpr (.inl rfl)⟩
  · exact tail w hw _ _ ⟨z,old,k⟩

private def Distinguished (Q : X → X → Prop) (e f : X) :=
  let up := Next Q e f
  let four := fun A => up (up (up (up A)))
  four (four (four (four (Origin Q))))

private theorem check_initial (one : ∀ x, Distinguished Q e f x → x=root) :
    Checked Q e f root (Initial Q e f) := by
  repeat' first
    | apply instruction h
    | exact done h
    | apply input h
    | exact stop h
    | exact at_root one
    | apply immediate h
    | apply later h
    | apply ExactPoint.next h
    | exact ExactPoint.origin h

theorem initial_rooted (base : Initial Q e f t) : ∃ root, Rooted Q e f t root := by
  have point : ExactPoint Q e f (Distinguished Q e f) := by
    repeat' first | apply ExactPoint.next h | exact ExactPoint.origin h
  obtain ⟨root,_,m,one⟩ := point
  obtain ⟨_,_,manual,single⟩ := initial_direct h
  refine ⟨root,m,(single t base).symm ▸ manual,?_,check_initial h one _ base⟩
  intro o ho
  obtain ⟨r,_,⟨a,b,_,hb,row⟩,_,c⟩ := base
  exact ⟨a,r,(hit_cell h c).mpr (.inl rfl),h.moves.zero_unique hb ho ▸ row⟩

theorem initial_support_iff (base : Initial Q e f t) {V : X → Prop} :
    Support Q e f t V ∧ (∃ x, V x) ↔ ∀ x, V x ↔ Mark Q e f x := by
  obtain ⟨_,g⟩ := initial_rooted h base
  exact g.inhabited_iff h

#print axioms check_initial
#print axioms initial_rooted
#print axioms initial_support_iff
end Concise.NativeIncidenceDiagram.LocalBook.Axis
