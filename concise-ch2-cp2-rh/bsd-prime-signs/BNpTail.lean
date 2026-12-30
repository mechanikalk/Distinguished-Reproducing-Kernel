import BNpBalance
import BNpBlock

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

/-- Remove the primes through b from the same row. A half-unit
    deficit now forces a half-unit block strictly beyond b, in every
    clearing. Iterating these blocks gives the original unboundedness
    test on prime powers alone. -/
theorem bnp_tail (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (fac : BBFactors Q e o F)
    (two : IntrinsicSum Q e e a)
    (low : ∀ u, rc_count Q e o u → ¬ SameRow Q u o →
      BSpLow Q e o (BSpRough Q e o u F) a)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    (∀ b, rc_count Q e o b → ¬ SameRow Q b o →
      ∃ n, BAInterval Q e o (BNpOnly Q e o (BSpRough Q e o t F)) a b n) ∧
    BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t F)) := by
  have ha := rc_succ (count_one w) two
  have src := bnp_only w (bsp_rough_data w data ht nt)
  suffices blocks : ∀ b, rc_count Q e o b → ¬ SameRow Q b o →
      ∃ n, BAInterval Q e o (BNpOnly Q e o (BSpRough Q e o t F)) a b n from
    ⟨blocks,bsp_tail_unbounded w src ha (ri_two_live w two) blocks⟩
  intro b hb nb
  obtain ⟨d,hd,nd,early⟩ := count_common_multiple w hb
  obtain ⟨u,hu,td⟩ := cd_mul w ht hd
  have nu := aq_live w td nt nd
  have out := bnp_only w (bsp_rough_data w data hu nu)
  obtain ⟨n,l,s,x,hn,nn,hl,nl,cover,scan,ax,small⟩ := low u hu nu
  obtain ⟨r,v,p,j,c,z,_,charge,le,lr,ls,jc,rv,cz⟩ :=
    bnp_balance w data one fac hu nu hn nn hl cover scan
  have hv := ba_count w charge
  obtain ⟨y,_,av⟩ := cd_mul w ha hv
  have ly := bnp_half w two hl nl hv le lr ls jc rv cz ax small av
  refine ⟨n,bnp_interval w src out ?_ ?_ hb nb hn hl nl cover charge ha av ly⟩
  · rintro m x y hm nm orig (⟨power,⟨_,yo⟩|⟨avoid,my⟩⟩|⟨_,yo⟩)
    · exact .inl yo
    · have keep : BSpAvoid Q e o t m :=
        fun p hp pm pt => avoid p hp pm (cd_trans w pt ⟨d,hd,td⟩)
      exact .inr (src.2.2 m m y x hm nm am_refl (.inl ⟨power,.inr ⟨keep,my⟩⟩) orig)
    exact .inl yo
  rintro m y hm nm mb (⟨⟨p,k,hp,pow,nk⟩,⟨_,yo⟩|⟨avoid,_⟩⟩|⟨_,yo⟩)
  · exact yo
  · have pm := (multiplicity_support w hp ((multiplicity_power w hp pow p).1 am_refl)).mpr nk
    have pd := cd_trans w pm (early m hm nm mb)
    exact (avoid p hp pm (cd_trans w pd ⟨t,ht,aq_comm w td (cd_axis w hd)⟩)).elim
  exact yo

#print axioms bnp_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
