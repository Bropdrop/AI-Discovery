import CofinalModel

namespace Rule30Submission.CofinalChecks
open Rule30Submission.CofinalModel
set_option Elab.async false

private theorem checked0 : group 0 = true := by decide +kernel
private theorem checked1 : group 1 = true := by decide +kernel
private theorem checked2 : group 2 = true := by decide +kernel
private theorem checked3 : group 3 = true := by decide +kernel
private theorem checked4 : group 4 = true := by decide +kernel
private theorem checked5 : group 5 = true := by decide +kernel
private theorem checked6 : group 6 = true := by decide +kernel
private theorem checked7 : group 7 = true := by decide +kernel
private theorem checked8 : group 8 = true := by decide +kernel
private theorem checked9 : group 9 = true := by decide +kernel
private theorem checked10 : group 10 = true := by decide +kernel
private theorem checked11 : group 11 = true := by decide +kernel
private theorem checked12 : group 12 = true := by decide +kernel
private theorem checked13 : group 13 = true := by decide +kernel
private theorem checked14 : group 14 = true := by decide +kernel
private theorem checked15 : group 15 = true := by decide +kernel
private theorem checked16 : group 16 = true := by decide +kernel
private theorem checked17 : group 17 = true := by decide +kernel
private theorem checked18 : group 18 = true := by decide +kernel
private theorem checked19 : group 19 = true := by decide +kernel
private theorem checked20 : group 20 = true := by decide +kernel
private theorem checked21 : group 21 = true := by decide +kernel
private theorem checked22 : group 22 = true := by decide +kernel
private theorem checked23 : group 23 = true := by decide +kernel
private theorem checked24 : group 24 = true := by decide +kernel
private theorem checked25 : group 25 = true := by decide +kernel
private theorem checked26 : group 26 = true := by decide +kernel
private theorem checked27 : group 27 = true := by decide +kernel
private theorem checked28 : group 28 = true := by decide +kernel
private theorem checked29 : group 29 = true := by decide +kernel
private theorem checked30 : group 30 = true := by decide +kernel
private theorem checked31 : group 31 = true := by decide +kernel
private theorem checked32 : group 32 = true := by decide +kernel
private theorem checked33 : group 33 = true := by decide +kernel
private theorem checked34 : group 34 = true := by decide +kernel
private theorem checked35 : group 35 = true := by decide +kernel
private theorem checked36 : group 36 = true := by decide +kernel
private theorem checked37 : group 37 = true := by decide +kernel
private theorem checked38 : group 38 = true := by decide +kernel
private theorem checked39 : group 39 = true := by decide +kernel
private theorem checked40 : group 40 = true := by decide +kernel
private theorem checked41 : group 41 = true := by decide +kernel
private theorem checked42 : group 42 = true := by decide +kernel
private theorem checked43 : group 43 = true := by decide +kernel
private theorem checked44 : group 44 = true := by decide +kernel
private theorem checked45 : group 45 = true := by decide +kernel
private theorem checked46 : group 46 = true := by decide +kernel
private theorem checked47 : group 47 = true := by decide +kernel
private theorem checked48 : group 48 = true := by decide +kernel
private theorem checked49 : group 49 = true := by decide +kernel
private theorem checked50 : group 50 = true := by decide +kernel
private theorem checked51 : group 51 = true := by decide +kernel
private theorem checked52 : group 52 = true := by decide +kernel
private theorem checked53 : group 53 = true := by decide +kernel
private theorem checked54 : group 54 = true := by decide +kernel
private theorem checked55 : group 55 = true := by decide +kernel
private theorem checked56 : group 56 = true := by decide +kernel
private theorem checked57 : group 57 = true := by decide +kernel
private theorem checked58 : group 58 = true := by decide +kernel
private theorem checked59 : group 59 = true := by decide +kernel
private theorem checked60 : group 60 = true := by decide +kernel
private theorem checked61 : group 61 = true := by decide +kernel
private theorem checked62 : group 62 = true := by decide +kernel
private theorem checked63 : group 63 = true := by decide +kernel
private theorem checked64 : group 64 = true := by decide +kernel
private theorem checked65 : group 65 = true := by decide +kernel
private theorem checked66 : group 66 = true := by decide +kernel
private theorem checked67 : group 67 = true := by decide +kernel
private theorem checked68 : group 68 = true := by decide +kernel
private theorem checked69 : group 69 = true := by decide +kernel
private theorem checked70 : group 70 = true := by decide +kernel
private theorem checked71 : group 71 = true := by decide +kernel
private theorem checked72 : group 72 = true := by decide +kernel
private theorem checked73 : group 73 = true := by decide +kernel
private theorem checked74 : group 74 = true := by decide +kernel
private theorem checked75 : group 75 = true := by decide +kernel
private theorem checked76 : group 76 = true := by decide +kernel
private theorem checked77 : group 77 = true := by decide +kernel
private theorem checked78 : group 78 = true := by decide +kernel
private theorem checked79 : group 79 = true := by decide +kernel
private theorem checked80 : group 80 = true := by decide +kernel
private theorem checked81 : group 81 = true := by decide +kernel
private theorem checked82 : group 82 = true := by decide +kernel
private theorem checked83 : group 83 = true := by decide +kernel
private theorem checked84 : group 84 = true := by decide +kernel
private theorem checked85 : group 85 = true := by decide +kernel
private theorem checked86 : group 86 = true := by decide +kernel
private theorem checked87 : group 87 = true := by decide +kernel
private theorem checked88 : group 88 = true := by decide +kernel
private theorem checked89 : group 89 = true := by decide +kernel
private theorem checked90 : group 90 = true := by decide +kernel
private theorem checked91 : group 91 = true := by decide +kernel
private theorem checked92 : group 92 = true := by decide +kernel
private theorem checked93 : group 93 = true := by decide +kernel
private theorem checked94 : group 94 = true := by decide +kernel
private theorem checked95 : group 95 = true := by decide +kernel
private theorem checked96 : group 96 = true := by decide +kernel
private theorem checked97 : group 97 = true := by decide +kernel
private theorem checked98 : group 98 = true := by decide +kernel
private theorem checked99 : group 99 = true := by decide +kernel
private theorem checked100 : group 100 = true := by decide +kernel
private theorem checked101 : group 101 = true := by decide +kernel
private theorem checked102 : group 102 = true := by decide +kernel
private theorem checked103 : group 103 = true := by decide +kernel
private theorem checked104 : group 104 = true := by decide +kernel

theorem all_groups (q : Fin 105) : group q = true := by
  fin_cases q
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63
  · exact checked64
  · exact checked65
  · exact checked66
  · exact checked67
  · exact checked68
  · exact checked69
  · exact checked70
  · exact checked71
  · exact checked72
  · exact checked73
  · exact checked74
  · exact checked75
  · exact checked76
  · exact checked77
  · exact checked78
  · exact checked79
  · exact checked80
  · exact checked81
  · exact checked82
  · exact checked83
  · exact checked84
  · exact checked85
  · exact checked86
  · exact checked87
  · exact checked88
  · exact checked89
  · exact checked90
  · exact checked91
  · exact checked92
  · exact checked93
  · exact checked94
  · exact checked95
  · exact checked96
  · exact checked97
  · exact checked98
  · exact checked99
  · exact checked100
  · exact checked101
  · exact checked102
  · exact checked103
  · exact checked104

end Rule30Submission.CofinalChecks
