#!/bin/sh
# usage (from the worktree root): scratch-meaning/abs/run.sh K File.lean [lean options]
M=$PWD/scratch-meaning/abs/k$1
F=$2
shift 2
lake env sh -c "LEAN_PATH=$M:\$LEAN_PATH lean $* -R $M -o $M/${F%.lean}.olean $M/$F" 2>&1
