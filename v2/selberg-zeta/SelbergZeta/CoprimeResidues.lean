import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Complex.Basic

/-! Primitive integer rows are partitioned into coprime residue classes and
integer translates. Their finite multiplicity is Euler's totient, proved from
the actual indexing types rather than imposed as a coefficient. -/

noncomputable section

namespace SelbergZeta

def CoprimeResidue (c : ℕ) := {a : Fin c // Nat.Coprime c a.val}

@[reducible]
def coprimeResidueFintype (c : ℕ) : Fintype (CoprimeResidue c) := by
  unfold CoprimeResidue
  infer_instance

attribute [instance] coprimeResidueFintype

theorem coprime_residue_lift_iff (c : ℕ) (q : ℤ) (a : Fin c) :
    IsCoprime (c : ℤ) (q * c + a.val) ↔ Nat.Coprime c a.val := by
  rw [add_comm, IsCoprime.add_mul_right_right_iff, Int.isCoprime_iff_nat_coprime]
  simp only [Int.natAbs_natCast]

def coprimeResidueEquiv (c : ℕ) [NeZero c] :
    (ℤ × CoprimeResidue c) ≃ {d : ℤ // IsCoprime (c : ℤ) d} :=
  Equiv.ofBijective (fun p ↦ ⟨p.1 * c + p.2.1.val,
    (coprime_residue_lift_iff c p.1 p.2.1).mpr p.2.2⟩) (by
      constructor
      · intro p q h
        have he : (p.1, p.2.1) = (q.1, q.2.1) :=
          (Int.divModEquiv c).symm.injective (congrArg Subtype.val h)
        apply Prod.ext
        · exact congrArg (fun r : ℤ × Fin c ↦ r.1) he
        · exact Subtype.ext (congrArg Prod.snd he)
      · intro d
        let p := Int.divModEquiv c d.1
        have he : p.1 * c + p.2.val = d.1 := (Int.divModEquiv c).symm_apply_apply d.1
        have hc : Nat.Coprime c p.2.val :=
          (coprime_residue_lift_iff c p.1 p.2).mp (he.symm ▸ d.2)
        exact ⟨(p.1, ⟨p.2, hc⟩), Subtype.ext he⟩)

theorem coprimeResidueEquiv_apply (c : ℕ) [NeZero c] (q : ℤ) (a : CoprimeResidue c) :
    (coprimeResidueEquiv c (q, a)).val = q * c + a.1.val := rfl

def coprimeResidueNatEquiv (c : ℕ) :
    CoprimeResidue c ≃ {a : ℕ // a < c ∧ Nat.Coprime c a} where
  toFun a := ⟨a.1.val, a.1.isLt, a.2⟩
  invFun a := ⟨⟨a.1, a.2.1⟩, a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_coprimeResidue (c : ℕ) : Nat.card (CoprimeResidue c) = c.totient := by
  rw [Nat.card_congr (coprimeResidueNatEquiv c), Nat.totient_eq_card_lt_and_coprime]
  rfl

theorem tsum_coprime_eq_residues (c : ℕ) [NeZero c] (f : ℤ → ℂ) :
    (∑' d : {d : ℤ // IsCoprime (c : ℤ) d}, f d.1) =
      ∑' p : ℤ × CoprimeResidue c, f (p.1 * c + p.2.1.val) :=
  ((coprimeResidueEquiv c).tsum_eq (fun d ↦ f d.1)).symm

end SelbergZeta
