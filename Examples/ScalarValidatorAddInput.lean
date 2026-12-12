import LeanSVM
-- A distinct module: the entrypoint consumes the input word, so constant
-- folding cannot eliminate the arithmetic.
def entry (x : UInt64) : UInt64 := UInt64.add x 7
