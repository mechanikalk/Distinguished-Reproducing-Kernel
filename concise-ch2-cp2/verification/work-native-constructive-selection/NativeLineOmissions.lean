import NativeConstructiveBridge

/-! The relation sees only whether the second coordinate of its first
argument is nonzero. The first and second returns disagree at the anchor. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeLineOmissions
open NativeCompletedScalarAlgebra
open NativeSelection (Vec anchor transverse generator generator_axis overlap_two zeroVec)
open NativeRelationSelection (Relation orthogonal returned)
open NativeIncidenceClaims (holds matching repeats)
open NativeIncidence (line line_overlap)

private def test : Relation 2 := fun x _ => x 1≠0

private theorem fails (d : Scalar) (hd : d≠0) :
    ¬ holds anchor (transverse d) test matching ∧
    ¬ holds anchor (transverse d) test repeats := by
  have h : returned anchor (transverse d) test anchor (zeroVec 2) := by
    unfold returned test
    rw [generator_axis]
    change -(1*d)≠(0 : Scalar)
    grind only
  constructor
  · intro hm
    have ho := (hm anchor (zeroVec 2)).mp h
    unfold orthogonal at ho
    rw [overlap_two] at ho
    change 1+(1*star 0+0*star 0)=(0 : Scalar) at ho
    rw [star_zero] at ho
    exact zero_ne_one (by grind only)
  · intro hr
    have hh := (hr anchor (zeroVec 2)).mpr h
    unfold returned test at hh
    rw [generator_axis,generator_axis] at hh
    change -((0*star d)*d)≠(0 : Scalar) at hh
    exact hh (by grind only)

private theorem axis_line (d t : Scalar) :
    orthogonal (line anchor (transverse d) t) anchor ↔ d*star d=1 := by
  unfold orthogonal
  rw [line_overlap,generator_axis,overlap_two,overlap_two]
  change 1+(-(0*star d*star (0*star d)+(-(1*d))*star (-(1*d)))+
    t*(0*star d*star 1+(-(1*d))*star 0))=(0 : Scalar) ↔ _
  rw [star_neg,star_mul,star_one,star_zero]
  grind only

theorem whole : ∃ (u v : Vec 2) (P : Relation 2),
    (¬ holds u v P matching) ∧ (¬ holds u v P repeats) ∧
    ∀ t, orthogonal (line u v t) u := by
  have h := fails 1 (Ne.symm zero_ne_one)
  refine ⟨anchor,transverse 1,test,h.1,h.2,fun t => (axis_line 1 t).mpr ?_⟩
  rw [star_one]
  grind only

theorem miss : ∃ (u v : Vec 2) (P : Relation 2),
    (¬ holds u v P matching) ∧ (¬ holds u v P repeats) ∧
    ¬ orthogonal (line u v 1) u := by
  have h := fails 2 (NativeCauchyScalars.cast_nat_ne_zero (n:=2) (by decide))
  refine ⟨anchor,transverse 2,test,h.1,h.2,fun hl => ?_⟩
  have he := (axis_line 2 1).mp hl
  rw [show star (2 : Scalar)=2 from NativeCauchyScalars.star_nat 2] at he
  have hn : (3 : Scalar)≠0 := NativeCauchyScalars.cast_nat_ne_zero (n:=3) (by decide)
  exact hn (by grind only)

#print axioms whole
#print axioms miss
end Concise.NativeLineOmissions
