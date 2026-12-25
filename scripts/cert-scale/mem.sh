#!/usr/bin/env bash
# Samples the certificate's `lean` processes while `certify` runs, and prints the largest
# resident size of one of them and of all of them together. Resident sizes count shared pages
# of the imported libraries once per process. Usage: mem.sh <pattern> -- <command..>
set -u
pat=$1
shift 2
"$@" &
job=$!
one=0
all=0
while kill -0 $job 2>/dev/null; do
  read -r o a < <(ps -eo rss=,comm=,args= | awk -v p="$pat" \
    '$2 == "lean" && index($0, p) { if ($1 > o) o = $1; a += $1 } END { print o + 0, a + 0 }')
  ((o > one)) && one=$o
  ((a > all)) && all=$a
  sleep 2
done
wait $job
rc=$?
echo "largest module ${one}kB, all at once ${all}kB"
exit $rc
