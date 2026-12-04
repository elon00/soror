import LeanVerify.Correctness
namespace LeanVerify
def sororInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (sororMint sororInit 2 (2 * sororUnitCostWei)).isSome = true := by decide
example : sororMint { sororInit with locked := 2 } 1 sororUnitCostWei = none := by decide
example : sororAcceptOwner sororInit 0 = none := by decide
end LeanVerify
