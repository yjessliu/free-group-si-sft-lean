import FreeSFT.Statement
import FreeSFT.Main

/-! The proofs have exactly the types of the frozen statements in `Statement.lean`. -/

open FreeSFT

example : type_of% @FreeSFT.periodic_dense_cylinder := @FreeSFT.periodic_dense_cylinder_proof
example : type_of% @FreeSFT.main := @FreeSFT.main_proof
