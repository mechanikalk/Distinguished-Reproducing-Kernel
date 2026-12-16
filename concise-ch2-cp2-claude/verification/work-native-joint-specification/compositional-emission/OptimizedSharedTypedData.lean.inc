def tyName : Ty → M String
  | .scalar => data "Ty" ".scalar"
  | .boolean => data "Ty" ".boolean"
  | .index => data "Ty" ".index"
  | .prod a b => do
      let a ← tyName a
      let b ← tyName b
      data "Ty" ("(.prod " ++ a ++ " " ++ b ++ ")")
  | .arrow a b => do
      let a ← tyName a
      let b ← tyName b
      data "Ty" ("(.arrow " ++ a ++ " " ++ b ++ ")")
  | .list a => do
      let a ← tyName a
      data "Ty" ("(.list " ++ a ++ ")")

def gammaName (Γ : List Ty) : M String := do
  let names ← Γ.mapM tyName
  data "List Ty" ("[" ++ String.intercalate ", " names ++ "]")

def stringApp (tag : String) (args : List String) : String :=
  (app tag (args.map atom)).1

partial def termNameAt (g : String) (Γ : List Ty) (a : Ty) (t : TypedTerm Γ a) : M String := do
  let tn ← tyName a
  let value ← match t with
  | .bound v => pure (stringApp ".bound" [(renderVar v).1])
  | .zero => pure ".zero"
  | .one => pure ".one"
  | .boolean b => pure (stringApp ".boolean" [toString b])
  | .neg t => do pure (stringApp ".neg" [← termNameAt g Γ .scalar t])
  | .add s t => do pure (stringApp ".add" [← termNameAt g Γ .scalar s,← termNameAt g Γ .scalar t])
  | .mul s t => do pure (stringApp ".mul" [← termNameAt g Γ .scalar s,← termNameAt g Γ .scalar t])
  | .inv t => do pure (stringApp ".inv" [← termNameAt g Γ .scalar t])
  | .star t => do pure (stringApp ".star" [← termNameAt g Γ .scalar t])
  | .pair (a := a) (b := b) s t => do
      pure (stringApp ".pair" [← termNameAt g Γ a s,← termNameAt g Γ b t])
  | .fst (a := a) (b := b) t => do
      pure (stringApp ".fst" [← termNameAt g Γ (.prod a b) t])
  | .snd (a := a) (b := b) t => do
      pure (stringApp ".snd" [← termNameAt g Γ (.prod a b) t])
  | .lam (a := a) (b := b) t => do
      pure (stringApp ".lam" [← termNameAt (← gammaName (a :: Γ)) (a :: Γ) b t])
  | .app (a := a) (b := b) f t => do
      pure (stringApp ".app" [← termNameAt g Γ (.arrow a b) f,← termNameAt g Γ a t])
  | .nil => pure ".nil"
  | .cons (a := a) t ts => do
      pure (stringApp ".cons" [← termNameAt g Γ a t,← termNameAt g Γ (.list a) ts])
  | .map (a := a) (b := b) xs body => do
      pure (stringApp ".map" [← termNameAt g Γ (.list a) xs,← termNameAt (← gammaName (a :: Γ)) (a :: Γ) b body])
  | .sum (a := a) xs body => do
      pure (stringApp ".sum" [← termNameAt g Γ (.list a) xs,← termNameAt (← gammaName (a :: Γ)) (a :: Γ) .scalar body])
  | .ite (a := a) c s t => do
      pure (stringApp ".ite" [← termNameAt g Γ .boolean c,← termNameAt g Γ a s,← termNameAt g Γ a t])
  data ("TypedTerm " ++ g ++ " " ++ tn) value

partial def formulaNameAt (g : String) (Γ : List Ty) (p : TypedFormula Γ) : M String := do
  let value ← match p with
  | .truth => pure ".truth"
  | .falsity => pure ".falsity"
  | .eq (a := a) s t => do
      pure (stringApp ".eq" [← termNameAt g Γ a s,← termNameAt g Γ a t])
  | .conj p q => do
      pure (stringApp ".conj" [← formulaNameAt g Γ p,← formulaNameAt g Γ q])
  | .imp p q => do
      pure (stringApp ".imp" [← formulaNameAt g Γ p,← formulaNameAt g Γ q])
  | .all a p => do
      pure (stringApp ".all" [← tyName a,← formulaNameAt (← gammaName (a :: Γ)) (a :: Γ) p])
  | .ex a p => do
      pure (stringApp ".ex" [← tyName a,← formulaNameAt (← gammaName (a :: Γ)) (a :: Γ) p])
  data ("TypedFormula " ++ g) value


def termName (Γ : List Ty) (a : Ty) (t : TypedTerm Γ a) : M String := do
  termNameAt (← gammaName Γ) Γ a t

def formulaName (Γ : List Ty) (p : TypedFormula Γ) : M String := do
  formulaNameAt (← gammaName Γ) Γ p
