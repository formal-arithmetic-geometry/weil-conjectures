BEGIN {
  OFS = "\t"
  print "variant", "pair", "index", "structurally_equal", "left_hash", "right_hash", "left_head", "right_head"
}

/^DCC_AO_ARG stage=post index=/ || /^DCC_LB_SOURCE_ARG index=/ {
  delete field
  for (i = 2; i <= NF; i++) {
    split($i, entry, "=")
    field[entry[1]] = entry[2]
  }
  variant = FILENAME ~ /control/ ? "control" : "intervention"
  if ($1 == "DCC_AO_ARG") {
    print variant, "post_value_diagram", field["index"], field["equal"], \
      field["valueHash"], field["diagramHash"], field["valueHead"], field["diagramHead"]
  } else {
    print variant, "final_inferred_declared", field["index"], field["equal"], \
      field["leftHash"], field["rightHash"], "", ""
  }
}
