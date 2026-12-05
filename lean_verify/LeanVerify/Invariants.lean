import LeanVerify.Transitions
namespace LeanVerify
def sororSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= sororMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
