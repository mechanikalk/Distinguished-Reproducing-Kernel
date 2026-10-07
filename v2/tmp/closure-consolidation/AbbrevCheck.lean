import Init
structure P where
 action : Nat → Option (Nat × Nat)
 kernel : Nat
abbrev P.R (p : P) (s t : Nat) : Prop := p.action s = some (p.kernel, t)
def p : P := ⟨fun n => some (1,n), 1⟩
example (n : Nat) : p.R n n := by simp [p]
