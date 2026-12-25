M=$PWD/scratch-meaning/two
lake env sh -c "LEAN_PATH=$M:\$LEAN_PATH lean $2 -R $M -o $M/${1%.lean}.olean $M/$1" 2>&1
