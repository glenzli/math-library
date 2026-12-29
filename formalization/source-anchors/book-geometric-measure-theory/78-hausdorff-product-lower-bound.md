# #h-627bc6cbfdfa1f6b 紧集积的 Hausdorff 维数下界

习题 #h-3c06dd106675ea2f（紧集积的 Hausdorff 维数下界）：设 $E\subset\mathbb R^d$、$F\subset\mathbb R^k$ 都是非空紧集，证明 $\dim_H(E\times F)\ge\dim_H E+\dim_H F$。说明有一个维数为零时如何处理。

解答 #h-a5bb0e7103e98318（对应 @h-3c06dd106675ea2f）：若两边维数都正，任取 $0<a<\dim_HE$、$0<b<\dim_HF$。由定理 6.5 分别构造集中于 $E,F$ 的概率测度 $\mu,\nu$，对闭球的质量上界分别为 $C_1r^a,C_2r^b$。在 $\mathbb R^{d+k}$ 的欧氏距离下，半径 $r$ 的闭球包含在两个坐标空间上半径均为 $r$ 的闭球之积中。因此 $\mu\otimes\nu$ 对它的质量不超过 $C_1C_2r^{a+b}$。由命题 6.2，$\dim_H(E\times F)\ge a+b$。让两个指数分别从下方逼近，得到所求。

若例如 $\dim_H F=0$，取 $y\in F$，则 $E\times\{y\}\subseteq E\times F$，且前者与 $E$ 等距。等距嵌入不会改变 Hausdorff 维数：向前送直径不增，反向用坐标投影也不增，故上下两个维数界一致。因此积集至少有 $\dim_HE$；若 $E$ 的维数是零、$F$ 的维数正则交换因子即可，若二者都是零则所求下界也为零。
