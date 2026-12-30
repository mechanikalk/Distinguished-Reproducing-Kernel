import BWsUpper4
import BWsUpper5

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

/-- Fading bounds the sum of the cleared reciprocal prefixes by
    n times the harmonic sum with a fixed cost per clearing. The
    magnification and cost are chosen before n and the clearing. -/
theorem bws_upper (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (thin : BOThin Q e o G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ c b, rc_count Q e o c ∧ rc_count Q e o b ∧
      ∀ n l u a y t z, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
        rc_count Q e o l → BACovers Q e o n l → BCnCovers Q e o n l →
        BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o n u →
        BOTotal Q e o (BSpSlice Q e o G l) n a →
        am_mul Q e o c l y → IntrinsicSum Q u y t → am_mul Q e o n t z →
        ∀ v, am_mul Q e o k a v → Within Q e o v z := by
  obtain ⟨i,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hi := rc_succ (count_one w) two
  have ni := ri_two_live w two
  obtain ⟨p,hp,four⟩ := cd_mul w hi hi
  obtain ⟨j,hj,ik⟩ := cd_mul w hi hk
  obtain ⟨m,hm,pj⟩ := cd_mul w hp hj
  have nj := aq_live w ik ni nk
  obtain ⟨c,hc,cost⟩ := bws_upper_mass w data thin hm (aq_live w pj (aq_live w four ni ni) nj)
  obtain ⟨b,hb,last⟩ := thin j hj nj
  refine ⟨c,b,hc,hb,?_⟩
  intro n l u a y t z hn nn bn hl cover triple scan mean cl uy nt v ka
  obtain ⟨s,mass⟩ := bcn_mass_read w data hn triple
  obtain ⟨x,ms,_⟩ := am_total w (cd_axis w hm) s
  obtain ⟨ht,lt,box⟩ := cost n l u s x y t hl cover scan mass ms cl uy
  exact bk_upper w (bws_upper_mean w data two four hk ik pj hn nn hl ht lt
    mass mean ms box (fun x u v => last n x u v hn nn bn) nt ka)

#print axioms bws_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
