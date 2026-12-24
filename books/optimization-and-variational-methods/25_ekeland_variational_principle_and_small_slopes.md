# 第二十五章　最小值没有取到，还能找到一个几乎没有下坡的点吗

一个函数可能沿着很远的方向不断下降，从来不碰到它的下界。就算已经找到函数值很低的点，也不能因此断定附近没有一道很陡的坡。Ekeland 原理的办法，是规定每走一段路至少要换到多少下降，再在仍值得走的地方继续挑点。函数值有下界，就会限制总路程；空间完备，就能把所有小步收到同一个点。这个点未必是真极小，却有一个对所有竞争者都成立的斜率证书。

## 25.1 将下降目标和移动距离放到一起

设 $(X,d)$ 是完备度量空间，$F:X\to(-\infty,\infty]$ 下半连续、在至少一点有限、有实数下界。记 $m=\inf_X F$。

**定理 25.1（Ekeland 变分原理）。** 若 $\varepsilon>0$、$\lambda>0$ 且 $F(x_0)\le m+\varepsilon$，则存在 $x_*\in X$，满足
$$
 F(x_*)\le F(x_0),\qquad d(x_*,x_0)\le\lambda,\qquad
 F(y)+\frac{\varepsilon}{\lambda}d(y,x_*)>F(x_*)\quad(y\ne x_*).
 \tag{25.1}
$$
最后一个条件表示，在以 $x_*$ 为中心加上线性距离代价后，$x_*$ 成为严格的全局最小点。

**证明。** 写 $\kappa=\varepsilon/\lambda$，对 $F(x)<\infty$ 定义
$$
                  S(x)=\{y:\ F(y)+\kappa d(y,x)\le F(x)\}.
$$
它是含 $x$ 的闭集。若 $x'\in S(x)$，三角不等式给 $S(x')\subset S(x)$。从 $x_0$ 递推选择 $x_{j+1}\in S(x_j)$，使
$$
                   F(x_{j+1})\le\inf_{S(x_j)}F+2^{-j}.
$$
不需要任何一步真正取到某个下确界。定义给
$\kappa d(x_{j+1},x_j)\le F(x_j)-F(x_{j+1})$，故 $F(x_j)$ 递减且有下界，步长之和至多 $\varepsilon/\kappa=\lambda$。序列 Cauchy，完备性给 $x_j\to x_*$。闭集和嵌套关系使 $x_*\in S(x_j)$ 对所有 $j$ 成立，所以 $F(x_*)\le F(x_0)$、距离也在所给范围内。

若 $y\in S(x_*)$，则它同时在每个 $S(x_j)$，所以 $F(y)\ge F(x_{j+1})-2^{-j}$。又因 $x_*\in S(x_j)$，既有 $F(x_*)\le F(x_j)$，也有 $F(x_{j+1})\le F(x_*)+2^{-j}$；从而 $F(x_j)\to F(x_*)$。于是 $F(y)\ge F(x_*)$，而 $y\in S(x_*)$ 又要求 $F(y)+\kappa d(y,x_*)\le F(x_*)$，所以 $y=x_*$。这就得到了对别点的严格不等式。$\square$

关键不是把原函数改成凸函数，也不是每一步走最陡方向；只需要能保证沿途总距离可求和。原始定理及其应用见 [Ekeland 的论文](https://doi.org/10.1016/0022-247X(74)90025-0)。

## 25.2 小斜率如何翻译成近临界条件

在 $F(x)<\infty$ 的点定义下降斜率
$$
 |\partial^- F|(x)=
   \limsup_{\substack{y\to x\\y\ne x}}
               \frac{(F(x)-F(y))_+}{d(x,y)} .
$$
若 $x$ 是孤立点，取值为零；当 $F(y)=+\infty$ 时该分子取零。由 (25.1)，得到 $|\partial^- F|(x_*)\le\varepsilon/\lambda$。

**推论 25.2（可微函数的近最小、近驻点可以同时取到）。** 若 $X$ 是 Banach 空间、$F$ 在整个空间实值且 Fréchet 可微，其他条件如上，则在 (25.1) 的 $x_*$ 处
$$
                         \|DF(x_*)\|_{X^*}\le\varepsilon/\lambda .
 \tag{25.2}
$$
特别地，存在 $x_j$ 使 $F(x_j)\to\inf F$ 且 $\|DF(x_j)\|_{X^*}\to0$。

**证明。** 对任意单位向量 $v$，分别以 $y=x_*+t v$ 与 $y=x_*-t v$ 代入 (25.1)，除以 $t>0$ 再令 $t\downarrow0$，便得到 $|DF(x_*)v|\le\varepsilon/\lambda$。取 $\varepsilon=j^{-2}$、$\lambda=j^{-1}$，每次先挑一个在 $j^{-2}$ 内的近极小起点，再用定理即可。$\square$

如果把空间换成一个闭约束集，依然可以使用 (25.1)，但只能沿可行方向读出微分不等式，不应把它自动变成全空间梯度的范数界。

## 25.3 完备性与下降规则各起什么作用

**命题 25.3（不完备时的失败机制）。** 若一个度量空间对所有实值、连续且下有界函数都满足定理 25.1 的结论，那么它必完备。

**证明。** 若不完备，在度量完备化里取一个遗漏的极限点 $\bar x$，令 $F(x)=d(x,\bar x)$。该函数连续，$\inf_X F=0$，但每个值都正。固定 $0<\kappa<1$，选 $\varepsilon,\lambda>0$ 使 $\varepsilon/\lambda=\kappa$，取一个满足近极小条件的 $x_0$。对任意候选 $x_*$，可取 $y$ 充分靠近 $\bar x$，使
$$
 F(y)+\kappa d(y,x_*)\le
          (1+\kappa)d(y,\bar x)+\kappa d(x_*,\bar x)<F(x_*).
$$
这与 (25.1) 矛盾。$\square$

**推论 25.4（下降能付清步长时有不动点）。** 若 $T:X\to X$ 满足
$$
             \kappa d(x,T(x))\le F(x)-F(T(x))\qquad(F(x)<\infty)
$$
其中 $\kappa>0$，且 $F$ 与 $X$ 满足原理的条件，则 $T$ 有不动点。

**证明。** 任选 $\varepsilon>0$，取 $\lambda=\varepsilon/\kappa$ 并应用原理。对所得 $x_*$，若 $T(x_*)\ne x_*$，(25.1) 对 $y=T(x_*)$ 给出的严格不等式恰与所给下降规则相反。故 $T(x_*)=x_*$。不需要 $T$ 本身连续。$\square$

这两个结果分别说明：花费有限的总路程不能在不完备空间里保证落脚；而下降本身也不够，只有下降量能同时控制步长时，才可把这种落脚变成不动点。

## 习题

<div data-mb-exercise="ch25-ex01">

**25.1** 对 $F(x)=e^x$、$X=\mathbb R$ 和 $x_0=\log\varepsilon$，任给 $\lambda>0$，直接构造一个满足 (25.1) 的 $x_*$。可以使用指数函数的严格切线不等式。

</div>

<div data-mb-exercise="ch25-ex02">

**25.2** 对 $X=[0,1]$、$F(x)=x$，取 $0<\varepsilon\le1$、$x_0=\varepsilon$、$\lambda=\varepsilon$。说明 (25.1) 强制 $x_*=0$，因此距离上界可恰好取等。

</div>

<div data-mb-exercise="ch25-ex03">

**25.3** 设 $C$ 是 Banach 空间的非空闭凸集，$F$ 在邻域 Fréchet 可微并在 $C$ 上下有界。将 Ekeland 原理用于 $C$，证明所得 $x_*\in C$ 满足
$DF(x_*)[y-x_*]\ge-(\varepsilon/\lambda)\|y-x_*\|$ 对每个 $y\in C$ 成立。

</div>

<div data-mb-exercise="ch25-ex04">

**25.4** 若在 Hilbert 空间上 $\nabla F$ 全局 $L$-Lipschitz、$L>0$，且 $F(x_0)-\inf F\le\varepsilon$，不移动 $x_0$ 也能给出怎样的梯度上界？证明它，并与 (25.2) 所需的假设比较。

</div>

<div data-mb-exercise="ch25-ex05">

**25.5** 在 $\mathbb R$ 取 $T(x)=x+1$、$F(x)=e^{-x}$。检查每一步函数值都严格下降，但不存在推论 25.4 所需的任何统一 $\kappa>0$。这一例和有不动点的结论为什么不矛盾？

</div>

[本章习题解答](SOLUTIONS.md#第二十五章)
