# #h-ef474f1b51229464 正分隔集合与两段的费用

习题 #h-91f8ade75318c0d1（正分隔集合与两段的费用）：　设 $E,F$ 是 $\mathbb R^n$ 中的两个非空集合，且
$$
d=\inf\{|x-y|:x\in E,\ y\in F\}>0.
$$
证明对每个 $s\ge0$，$\mathcal H^s(E\cup F)=\mathcal H^s(E)+\mathcal H^s(F)$。用这一结论求 $\mathcal H^1([0,1]\cup[2,4])$。

解答 #h-05a2840ab750f414（对应 @h-91f8ade75318c0d1）：取 $0<\delta<d$。一块直径不超过 $\delta$ 的盖片不可能同时遇到 $E$ 和 $F$，否则它含有相距至少 $d$ 的两点。任取 $E\cup F$ 的一个 $\delta$ 覆盖，删掉与两者都不相交的盖片，余下两组分别覆盖 $E$ 和 $F$。这两组没有共用盖片，所以按定义 1.1，原覆盖的总费用至少为 $\mathcal H_\delta^s(E)+\mathcal H_\delta^s(F)$。取下确界得到同样的下界。反向不等式由命题 1.3 在尺度 $\delta$ 下的次可加性给出，故
$$
\mathcal H_\delta^s(E\cup F)=\mathcal H_\delta^s(E)+\mathcal H_\delta^s(F)
\qquad (0<\delta<d).
$$
令 $\delta\downarrow0$，按定义 1.2 得所需等式。若右边有一项趋于 $+\infty$，非负性保证和也趋于 $+\infty$；两项都有限时用通常的极限加法。

$[0,1]$ 与 $[2,4]$ 的距离为 $1$。应用刚证明的等式和命题 1.7，所求一维外测度为 $1+2=3$。
