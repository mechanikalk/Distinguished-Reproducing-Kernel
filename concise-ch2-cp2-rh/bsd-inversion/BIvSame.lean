import BCrReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- A scan on agreeing rows can keep the very same result, even
    if those rows offer different representatives at each input. -/
theorem biv_copy (w : rw_marked Q e o f M D P)
    (move : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → F i u → ∃ v, G i v ∧ SameRow Q u v)
    (hit : BOScan Q e o F d n x) : BOScan Q e o G d n x := by
  refine hit (BOScan Q e o G d) (fun _ _ io uo => bo_start io uo) ?_
  intro i j u v hi old ij add
  refine bo_next hi old ij ?_
  rcases add with ⟨jd,a,ja,ua⟩|skip
  · obtain ⟨b,jb,ab⟩ := move j a (rc_succ hi ij) (roc_live w hi ij) ja
    exact .inl ⟨jd,b,jb,(ag_rows w am_refl ab am_refl).mp ua⟩
  exact .inr skip

/-- Both the ordinary and the cleared signed totals are preserved.
    For partial clearings the proof starts from a reading and needs
    no existence hypothesis about the missing entries. -/
theorem biv_copy_total (w : rw_marked Q e o f M D P)
    (out : BOData Q e o G) (eq : BOAgree Q e o F G) :
    (∀ n x, BOTotal Q e o F n x → BOTotal Q e o G n x) ∧
    (∀ l n x, BOTotal Q e o (BSpSlice Q e o F l) n x →
      BOTotal Q e o (BSpSlice Q e o G l) n x) := by
  have step : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → F i u →
      ∃ v, G i v ∧ SameRow Q u v := by
    intro i u hi ni iu
    obtain ⟨v,iv⟩ := out.1 i hi ni
    exact ⟨v,iv,eq i u v hi ni iu iv⟩
  refine ⟨fun _ _ => biv_copy w (fun _ u _ _ hit => ⟨u,biv_copy w step hit,am_refl⟩),?_⟩
  intro l n x
  refine biv_copy w (fun _ u _ _ hit => ⟨u,biv_copy w ?_ hit,am_refl⟩)
  rintro i v hi ni ⟨q,a,hq,iq,ia,qa⟩
  obtain ⟨b,ib,ab⟩ := step i a hi ni ia
  exact ⟨v,⟨q,b,hq,iq,ib,am_move w qa am_refl ab am_refl⟩,am_refl⟩

/-- In particular, every fitted list and every rejected insertion
    can be checked without changing the primes or the clearing. -/
theorem biv_fit (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (eq : BOAgree Q e o F G)
    (fit : BSgFit Q e o A B H F) : BSgFit Q e o A B H G := by
  refine bv_map fit ?_
  rintro p _ ⟨c,N,tally,ce,check⟩
  refine ⟨c,N,tally,ce,?_⟩
  intro m l a v z hm miss pm read
  have rev : BOAgree Q e o G F := fun _ _ _ hi ni left right =>
    am_rev (eq _ _ _ hi ni right left)
  exact check m l a v z hm miss pm ((biv_copy_total w data rev).2 l p a read)

#print axioms biv_copy
#print axioms biv_copy_total
#print axioms biv_fit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
