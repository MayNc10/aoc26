def woodlandCritters := ["owl", "bug", "snail"]

def third(xs: List α) (ok : xs.length > 2) : α := xs[2]

#eval third woodlandCritters (by decide)

def thirdOption(xs : List α) : Option α := xs[2]?

#eval thirdOption woodlandCritters

#eval thirdOption ["deer", "silly"]

theorem twoPlusThreeIsFive: 2 + 3 = 5 := by rfl

def fifth(xs : List α) (ok : xs.length > 4) : α := xs[4]
