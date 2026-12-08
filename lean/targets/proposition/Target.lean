import Mathlib

/-- A cycle starts at its maximum, with fixed points represented by singleton cycles. -/
def MaoFoaticRow7.canonicalWord {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    List (Fin (n + 1)) :=
  let maxima := Finset.univ.filter fun x => ∀ y, p.SameCycle x y → y ≤ x
  (maxima.sort (· ≤ ·)).flatMap fun x => if p x = x then [x] else p.toList x

/-- Read the concatenated cycles as a one-line permutation. -/
noncomputable def MaoFoaticRow7.foata {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 1)) :=
  Function.invFun (fun w : Equiv.Perm (Fin (n + 1)) => List.ofFn fun i => w i)
    (MaoFoaticRow7.canonicalWord p)

/-- Rotate a one-line permutation by reversing its positions and complementing its values. -/
def MaoFoaticRow7.rotate {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 1)) :=
  (Fin.revPerm.trans p).trans Fin.revPerm

/-- The action is Foata, rotated inverse, inverse Foata, and inversion, in that order. -/
noncomputable def MaoFoaticRow7.action {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 1)) :=
  (Function.invFun (@MaoFoaticRow7.foata n) (MaoFoaticRow7.rotate (MaoFoaticRow7.foata p).symm)).symm

/-- Integer-valued fixed-point indicator. Paper labels are Lean indices plus one. -/
def MaoFoaticRow7.fix {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1)) : ℤ :=
  if p x = x then 1 else 0

/-- Table 4, row 7. The telescoping function is the first fixed-point indicator. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (p : Equiv.Perm (Fin (n + 1))),
    MaoFoaticRow7.fix p 0 - MaoFoaticRow7.fix p (Fin.last n) =
      MaoFoaticRow7.fix p 0 - MaoFoaticRow7.fix (MaoFoaticRow7.action p) 0
