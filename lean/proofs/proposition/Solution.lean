-- trureturing-ref: 0f32282effa807a75103fd2a4049cebab2bf2f71
import Target
import D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour

open D5.S3.Combinatorics.FundamentalBijection

private theorem row7_foata_eq (n : ℕ) :
    @MaoFoaticRow7.foata n = @MaoFoatic.foataForward n := by
  let oneLine : Equiv.Perm (Fin (n + 1)) → List (Fin (n + 1)) :=
    fun w => List.ofFn fun i => w i
  have hinj : Function.Injective oneLine := by
    intro w v h
    apply Equiv.ext
    intro i
    exact congrFun (List.ofFn_injective h : (fun j => w j) = (fun j => v j)) i
  funext p
  have hcanonical : MaoFoaticRow7.canonicalWord p = MaoFoatic.canonicalWord p := by
    unfold MaoFoaticRow7.canonicalWord MaoFoatic.canonicalWord MaoFoatic.cycleMaxima
    rw [show (Finset.univ.filter fun x => ∀ y, p.SameCycle x y → y ≤ x) =
        Finset.univ.filter (MaoFoatic.IsCycleMax p) by
      ext x
      simp [MaoFoatic.IsCycleMax]]
    rfl
  have hword : oneLine (MaoFoatic.foataForward p) = MaoFoaticRow7.canonicalWord p := by
    rw [hcanonical]
    change List.ofFn (fun i => MaoFoatic.foataForward p i) = MaoFoatic.canonicalWord p
    apply List.ext_getElem
    · simp [MaoFoatic.length_canonicalWord]
    · intro i hi hj
      rw [List.getElem_ofFn]
      rfl
  change Function.invFun oneLine (MaoFoaticRow7.canonicalWord p) = MaoFoatic.foataForward p
  rw [← hword, Function.leftInverse_invFun hinj]

private theorem row7_inverse_foata_eq (n : ℕ) (w : Equiv.Perm (Fin (n + 1))) :
    Function.invFun (@MaoFoatic.foataForward n) w = MaoFoatic.foataInverse w := by
  have hinj : Function.Injective (@MaoFoatic.foataForward n) :=
    (@MaoFoatic.foata n).injective
  exact (congrArg (Function.invFun (@MaoFoatic.foataForward n))
    (MaoFoatic.foataForward_foataInverse w)).symm.trans
    (Function.leftInverse_invFun hinj (MaoFoatic.foataInverse w))

theorem MaoFoaticRow7.action_eq (n : ℕ) (p : Equiv.Perm (Fin (n + 1))) :
    MaoFoaticRow7.action p = MaoFoaticTableFour.foatic MaoFoaticTableFour.antidiagonal Equiv.symm p := by
  unfold MaoFoaticRow7.action
  rw [row7_foata_eq n, row7_inverse_foata_eq n]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n p
  rw [MaoFoaticRow7.action_eq n p]
  exact MaoFoaticTableFour.table4_row7 p
