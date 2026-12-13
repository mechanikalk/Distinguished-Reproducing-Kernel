import NativeFrameSolution

/-! Closure of the scalar norm image under one increment.
A reached endpoint suffices, since the polar edge of a nonzero
scalar reverses its norm by multiplication. No nonvanishing
condition is imposed on the output of the increment. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Conjugate Pairing Numeral)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c o u v : X}

def Represented (Q : X → X → Prop) (e f a : X) :=
  ∃ x, NormGraph Q e f x a

def ReachedStep (Q : X → X → Prop) (e f i : X) :=
  ∀ x a b, PointReached Q e f i x → NormGraph Q e f x a → Plus Q e f e a b →
    Represented Q e f b

def NormStep (Q : X → X → Prop) (e f : X) :=
  ∀ a b, Represented Q e f a → Plus Q e f e a b → Represented Q e f b

def NormSum (Q : X → X → Prop) (e f : X) :=
  ∀ a b c, Represented Q e f a → Represented Q e f b → Plus Q e f a b c →
    Represented Q e f c

theorem norm_input (n : NormGraph Q e f x a) : Radial Q e x := by
  obtain ⟨_,c,_⟩ := n
  exact c.1

theorem norm_output (n : NormGraph Q e f x a) : Radial Q e a := by
  obtain ⟨_,_,m⟩ := n
  exact product_axis m

variable (h : Three Q e f i)
include h

theorem zero_norm (ho : Origin Q o) : NormGraph Q e f o o :=
  ⟨o,h.real_conj (h.real_zero ho),(h.drawing_arithmetic.identities o o ho (zero_axis ho)).2.2⟩

theorem unit_norm : NormGraph Q e f e e :=
  ⟨e,h.real_conj h.real_one,h.ground.2.moves.times_one h.ground.2.reflection (.inl rfl)⟩

theorem norm_origin (n : NormGraph Q e f x a) : Origin Q a ↔ Origin Q x := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,c,m⟩ := n
  exact p.norm_zero r pr c (h.drawing_comm m)

theorem represented_product (na : Represented Q e f a) (nb : Represented Q e f b)
    (m : Times Q e f a b c) : Represented Q e f c := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨x,nx⟩ := na
  obtain ⟨y,ny⟩ := nb
  obtain ⟨z,mz⟩ := p.product_exists r pr (norm_input nx) (norm_input ny)
  obtain ⟨_,nz⟩ := norm_of_axis h (product_axis mz)
  exact ⟨z,(p.full_rays r pr).single (norm_times h nx ny nz mz) m ▸ nz⟩

theorem reached_step_iff : ReachedStep Q e f i ↔ NormStep Q e f := by
  refine ⟨?_,fun step x _ _ _ nx => step _ _ ⟨x,nx⟩⟩
  rintro step a b ⟨x,nx⟩ add
  rcases reached_or_reciprocal h nx with seen|⟨y,c,seen,ny,inv⟩
  · exact step x a b seen nx add
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨t,inc⟩ := p.sum_exists ho (.inl rfl) (norm_output ny)
  have nt := step y c t seen ny inc
  obtain ⟨_,m⟩ := p.product_exists r pr (norm_output nx) inc.1
  have sum := p.left_dist r pr h.no_box inc (p.times_one r (norm_output nx)) inv m
  exact represented_product h ⟨x,nx⟩ nt (p.single ho sum (p.commute ho add) ▸ m)

theorem norm_step_iff : NormStep Q e f ↔ NormSum Q e f := by
  refine ⟨?_,fun sum a b na => sum e a b ⟨e,unit_norm h⟩ na⟩
  rintro step a b c ⟨x,nx⟩ ⟨y,ny⟩ ab
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  rcases p.origin_split r (norm_input nx) with ox|nz
  · have oa := (norm_origin h nx).mpr ox
    have eq := p.single ho (p.plus_zero (norm_output ny) oa) (p.commute ho ab)
    exact ⟨y,eq ▸ ny⟩
  obtain ⟨_,d,_,nd,rd,div⟩ := h.norm_ratio nx nz ny
  obtain ⟨t,inc⟩ := p.sum_exists ho (.inl rfl) rd
  have nt := step d t ⟨_,nd⟩ inc
  obtain ⟨_,m⟩ := p.product_exists r pr (norm_output nx) inc.1
  have sum := p.left_dist r pr h.no_box inc (p.times_one r (norm_output nx)) div m
  exact represented_product h ⟨x,nx⟩ nt (p.single ho sum ab ▸ m)

theorem reached_sum_iff : ReachedStep Q e f i ↔ NormSum Q e f :=
  (reached_step_iff h).trans (norm_step_iff h)

#print axioms Represented
#print axioms ReachedStep
#print axioms NormStep
#print axioms NormSum
#print axioms represented_product
#print axioms reached_step_iff
#print axioms norm_step_iff
#print axioms reached_sum_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
