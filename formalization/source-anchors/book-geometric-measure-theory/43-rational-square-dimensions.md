# #h-d6057c204901858f 有理平方点集的两种维数

例 #h-c58c374d7cabd60f（有界稠密可数集的两种维数）：设 $D=(\mathbb Q\cap[0,1])^2$。则 $D$ 在 $S=[0,1]^2$ 中稠密，且
$$
\dim_{\mathrm H}D=0<2=\dim_{\mathrm B}D.
$$

**证明。** $D$ 可数，因为有理数可数，两个可数集的笛卡尔积仍可数。对任意 $(x,y)\in S$，点
$$
\left(\frac{\lfloor mx\rfloor}{m},\frac{\lfloor my\rfloor}{m}\right)
$$
属于 $D$，并在正整数 $m\to\infty$ 时趋于 $(x,y)$。而 $S$ 是包含 $D$ 的闭集，所以 $\overline D=S$。由命题 4.7 和例 4.5，$D$ 的盒维数为 $2$。

再看 Hausdorff 维数。命题 1.10 已证明任意欧氏空间中的可数集都有零 Hausdorff 维数；其关键是例题 1.4 中为枚举中的每个点单独分配可求和的覆盖代价。因此 $\dim_{\mathrm H}D=0$，无需从头再构造一份覆盖。
