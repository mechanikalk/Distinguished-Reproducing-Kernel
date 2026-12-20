import AbcMassLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f B R W U F l : X}

/-- Encode the label p and the index j as B (A p + j) + z.
    Reading z first determines the inner radix A = R^(z+1),
    even when the two witnesses use different representatives. -/
theorem abc_bucket_code (w : rw_marked Q e o f M D P) {S : X → X → X → Prop}
    (two : IntrinsicSum Q e e F) (hB : rc_count Q e o B) (hR : rc_count Q e o R)
    (hW : rc_count Q e o W) (wb : am_mul Q e o B W U)
    (cover : ∀ a b j, S a b j → rc_count Q e o j ∧
      ∃ c z i d A C p, rc_count Q e o z ∧ Smaller Q e o z B ∧ IntrinsicSum Q z e i ∧
        rpow_at Q e o R i A ∧ rc_count Q e o p ∧ Smaller Q e o p C ∧
        AbcLabel Q e o B l F a b c p ∧ Smaller Q e o j A ∧ rc_count Q e o C ∧
        am_mul Q e o A C d ∧ Within Q e o d W) : AbcAtMost Q e o U S := by
  intro n T hn all sep
  refine abc_pigeon w (R := fun x y => ∃ a b c j z i A p u, T x a b j ∧
    IntrinsicSum Q z e i ∧ rpow_at Q e o R i A ∧ AbcLabel Q e o B l F a b c p ∧
    CountDivision Q e o A u p j ∧ CountDivision Q e o B y u z)
    hn (count_mul w hB hW wb) ?_ ?_
  · intro x hx xn
    obtain ⟨a,b,j,tx,hit⟩ := all x hx xn
    obtain ⟨hj,c,z,i,d,A,C,p,hz,zB,zi,ri,hp,pC,label,jA,_,AC,dW⟩ := cover a b j hit
    obtain ⟨u,hu,put,ud⟩ := abc_append w (abc_power_count w hR ri) hp hj pC jA AC
    have uW := (abc_order w hW hu).resolve_left
      (fun Wu => read_no_back w ud (within_trans w dW Wu))
    obtain ⟨y,hy,tag,yU⟩ := abc_append w hB hu hz uW zB wb
    exact ⟨y,hy,yU,a,b,c,j,z,i,A,p,u,tx,zi,ri,label,put,tag⟩
  rintro x y m n' ⟨a,b,c,j,z,i,A,p,u,tx,zi,ri,left,put,tag⟩
    ⟨a',b',c',j',z',i',A',p',u',ty,zi',ri',right,put',tag'⟩ mn
  obtain ⟨uu,zz⟩ := abc_decode w hB tag tag' mn
  have ii := (an_group w).single ((ag_rows w zz am_refl am_refl).mp zi) zi'
  have AA := rpow_congr w ri ri' am_refl ii
  obtain ⟨pp,jj⟩ := abc_decode w (abc_power_count w hR ri) put (abc_word_modulus w (am_rev AA) put') uu
  obtain ⟨aa,bb,_⟩ := abc_label_decode w hB two left right pp
  exact sep x y a b j a' b' j' tx ty aa bb jj

#print axioms abc_bucket_code
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
