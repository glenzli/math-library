# #h-ede31e81b6841e02 形式 Laurent 留数变换

定理 #h-e536b212ccde7c6d（引理 8.1）：对有理系数形式 Laurent 级数 H（负次项只有有限个），记 res H=H 的 −1 次系数。任意 Laurent 级数的形式导数留数为零。设 g 为任意常数项非零的有理形式幂级数，f=Xg；在真正的 Mathlib LaurentSeries 上，H(f) 是由实际幂级数 substitution 沿 X 的幂的局部化得到的环同态，保常数、将 X 映到 f、将任意整数幂 X^k 映到 f^k。对所有 H 都有 res H=res(H(f)f')，其中 f' 是真正的形式 Laurent 导数。证明使用已验收的有限系数换元恒等式和 LaurentSeries 实际局部化的分母清除，而非解析变量换元。
