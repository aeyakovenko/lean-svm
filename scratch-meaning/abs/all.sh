#!/bin/sh
# from the worktree root: generate, prove and measure the fixture with K joins, for each argument
A=scratch-meaning/abs
for k in "$@"; do
  python3 $A/mk.py $k
  $A/run.sh $k Fix.lean && $A/run.sh $k Gen.lean && $A/run.sh $k Prog.lean
  cp $A/World.lean $A/Emit.lean $A/Real.lean $A/Measure.lean $A/k$k/
  $A/run.sh $k World.lean && OUT=$PWD/$A/k$k $A/run.sh $k Emit.lean
  $A/run.sh $k Abs.lean && $A/run.sh $k Real.lean && echo "== k=$k" && $A/run.sh $k Measure.lean
done
