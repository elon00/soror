import LeanVerify.Invariants
namespace LeanVerify
theorem soror_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : sororMint st amt val = none := by
  simp [sororMint, hLock]

theorem soror_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * sororUnitCostWei) : sororMint st amt val = none := by
  unfold sororMint
  simp [Nat.not_le_of_lt hUnder]

theorem soror_zero_owner_rejected (st : ContractState) :
    sororAcceptOwner st 0 = none := by
  simp [sororAcceptOwner]
end LeanVerify
