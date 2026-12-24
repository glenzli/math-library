# 第三十八章　矩形中的分拆怎样数出 sl₂ 的对称复合

把二元 $d$ 次形式本身当作向量，再取它的 $m$ 次对称幂，得到的通常不是所有 $md$ 次二元形式。因为前一种做法保留了 $m$ 个因子分别来自哪个旧基向量，等于保留了指数的分组方式。这种多出来的信息恰可由一个矩形内的分拆记录：分拆的个数先给一个权空间的维数，相邻两个个数作差，才给出真正的不可约重数。

## 38.1 权空间首先是一个整数分拆问题

全章在 $\mathbb C$ 上工作。沿用[第二章](02_highest_weights_and_polynomial_modules.md)的 $V_d=\operatorname{Sym}^d(\mathbb C^2)$，它以 $v_j=x^{d-j}y^j$（$0\le j\le d$）为基；$\mathfrak{sl}_2$ 的标准元 $h=x\partial_x-y\partial_y$ 在 $v_j$ 上给权 $d-2j$。

在 $\operatorname{Sym}^m(V_d)$ 里，基向量写成 $v_0^{a_0}\cdots v_d^{a_d}$，其中 $\sum_j a_j=m$。这里的乘积在以 $V_d$ 为生成空间的对称代数中进行，**不要**把各 $v_j$ 都代回同一对变量后相乘；那样会将不同基向量错误地识别成同一个 $md$ 次单项式。权按因子相加，基向量权为

$$
md-2r,\qquad r=\sum_{j=0}^d j a_j.
$$

把各 $j$ 重复 $a_j$ 次并排成非增序，去掉等于零的部分，得到 $r$ 的一个分拆，至多 $m$ 个部分，每部分至多 $d$。缺的部分以零补到 $m$ 项后，能唯一恢复所有 $a_j$。记这种分拆的数目为 $p_{m,d}(r)$，它就是对应权空间的维数。其生成式是矩形分拆多项式（Gaussian 二项式）；下文只用分拆的具体计数，不需要先证明它的乘积形式。

## 38.2 为什么取相邻的差，而不是直接把权维数当重数

按[第三章](03_complete_reducibility_and_tensor_products.md)，有限维 $\mathfrak{sl}_2(\mathbb C)$ 模完全可约，简单模 $V_\ell$ 的权为 $\ell,\ell-2,\ldots,-\ell$，每个重数为一。同一个权可能横跨许多简单分量，所以只看一个权的维数不会给出那个最高权的数目。

**定理 38.1（Cayley–Sylvester 权差公式）。** 当 $0\le r\le\lfloor md/2\rfloor$ 时，简单模 $V_{md-2r}$ 在 $\operatorname{Sym}^m(V_d)$ 中出现的重数为

$$
p_{m,d}(r)-p_{m,d}(r-1),
\qquad p_{m,d}(-1)=0.
$$

除此之外没有其他最高权的简单模。

**证明。** 记当前非负权为 $w=md-2r$。简单分量若含权 $w$，其最高权至少为 $w$，并且与 $w$ 同奇偶。最高权严格大于 $w$ 时，这个分量同时各贡献一个权 $w$ 与一个权 $w+2$；最高权恰好为 $w$ 时，只贡献权 $w$。将这两个权空间维数相减便只留下最高权等于 $w$ 的分量数。没有其他类型，因为所有权的奇偶都固定为 $md$ 的奇偶，最高权必在实际出现的非负权中。

例如 $\operatorname{Sym}^3(V_2)$ 在 $r=0,1,2,3$ 的矩形分拆数是 $1,1,2,2$：最后一个数来自 $2+1$ 和 $1+1+1$。取差只有 $r=0,2$ 非零，所以

$$
\operatorname{Sym}^3(V_2)\cong V_6\oplus V_2.
$$

两个分量的维数分别为七与三，和为十，也等于三维空间的三次对称幂维数。取差的做法同时给出一个组合结论：矩形分拆数在到达中点前不下降，但证明使用的是完全可约性，不要求先设计一个分拆插入双射。

## 38.3 把矩形转置，得到 Hermite 互易

对一个位于 $m$ 行、$d$ 列矩形中的 Ferrers 图形，沿对角线转置，把它送到 $d$ 行、$m$ 列的矩形，格子总数 $r$ 不变。故 $p_{m,d}(r)=p_{d,m}(r)$。由权差公式，两个模有同样的简单分量重数，因此有

$$
\operatorname{Sym}^m(V_d)\cong \operatorname{Sym}^d(V_m)
\qquad\text{作为 }\mathfrak{sl}_2\text{ 模}.
$$

这就是 Hermite 互易。这里识别的是同构类；转置只提供两个权基的计数对应，并没有证明逐个转置基向量便保持升降算子。后者需要额外构造，不能从相等的维数自动推出。

一个便于实际使用的特例是 $m=2$。当 $r\le d$，至多两部分的分拆有 $\lfloor r/2\rfloor+1$ 种，因为较小部分可取 $0,\ldots,\lfloor r/2\rfloor$。相邻取差恰在偶数 $r$ 为一，所以

$$
\operatorname{Sym}^2(V_d)
\cong \bigoplus_{j=0}^{\lfloor d/2\rfloor} V_{2d-4j}.
$$

## 练习

<div data-mb-exercise="ch38-ex01">

分别在 $m=1$ 和 $d=1$ 时应用权差公式，验证它退化为原来的不可约模型。也可以说明 $m=0$ 的情形。

</div>

<div data-mb-exercise="ch38-ex02">

求 $\operatorname{Sym}^4(V_2)$ 的全部简单分量，并核对总维数。列出非负权对应的各矩形分拆数。

</div>

<div data-mb-exercise="ch38-ex03">

求 $\operatorname{Sym}^2(V_3)$ 的分解；再用权基 $v_i\wedge v_j$（$i<j$）独立求 $\bigwedge^2(V_3)$ 的分解，并核对维数。

</div>

<div data-mb-exercise="ch38-ex04">

用 Hermite 互易求 $\operatorname{Sym}^5(V_2)$ 的分解，说明如何从 $\operatorname{Sym}^2(V_5)$ 更快算出。再算两边空间维数。

</div>

<div data-mb-exercise="ch38-ex05">

在 $\operatorname{Sym}(V_2)$（把 $v_0,v_1,v_2$ 当成独立生成元）中，证明 $\mathfrak{sl}_2$ 不变量环由 $v_0v_2-v_1^2$ 生成。可先用权差计算每次数的平凡分量维数，再做直接微分检查。

</div>
