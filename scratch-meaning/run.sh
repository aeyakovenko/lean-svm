#!/bin/sh
# usage: run.sh File.lean  (from the worktree root)
M=$PWD/scratch-meaning
lake env sh -c "LEAN_PATH=$M:\$LEAN_PATH lean -R $M -o $M/${1%.lean}.olean $M/$1" 2>&1
