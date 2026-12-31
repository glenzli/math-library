# #h-59d2d4cdb58b9539 整数商模层的泛点与闭点茎

练习 #h-a060f0984bbd9313（10.3）　设 $n\ge 2$。取 $\operatorname{Spec}\mathbb Z$ 上由 $\mathbb Z/n\mathbb Z$ 给出的仿射模层。泛点 $(0)$ 处的分母包含 $n$，故茎为零。在闭点 $(p)$，若素数 $p$ 不整除 $n$，同样可把 $n$ 变为单位，茎为零。

若 $n=p^e m$ 且 $p\nmid m$，闭点茎通过模 $p^e$ 的约化计算。所有分母都在 $\mathbb Z/p^e\mathbb Z$ 中可逆，约化映射满射，并且其核由可逆分母 $m$ 杀掉。因此这个约化实现了模的局部化，茎同构于 $\mathbb Z/p^e\mathbb Z$。约化也从 $\mathbb Z_{(p)}$ 延拓，核为 $p^e\mathbb Z_{(p)}$，故得到题解中的商表示。
