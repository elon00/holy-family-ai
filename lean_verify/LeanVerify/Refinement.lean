import LeanVerify.Correctness
namespace LeanVerify
def holy_family_aiInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (holy_family_aiMint holy_family_aiInit 2 (2 * holy_family_aiUnitCostWei)).isSome = true := by decide
example : holy_family_aiMint { holy_family_aiInit with locked := 2 } 1 holy_family_aiUnitCostWei = none := by decide
example : holy_family_aiAcceptOwner holy_family_aiInit 0 = none := by decide
end LeanVerify
