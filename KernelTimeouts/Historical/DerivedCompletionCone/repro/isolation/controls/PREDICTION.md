# Reserved mixed layout prediction

Before measuring the 16-component mixed layout (`Y (i / 4)`), predict four
costly group comparisons, one for each of `Y 0`, `Y 1`, `Y 2`, `Y 3`, conditional
on the cache following the reduced receiver expression. With the published
16-component distinct and shared gaps, the two-point empirical interpolation
is `109931 + (4 - 1) * (500254 - 109931) / 15 = 187996` stock HB (rounded).
This prediction may fail if the unreduced index remains in a receiver key.
