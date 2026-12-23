# 第十九章　没有把近端步算到全精度，怎样仍能保证每次推进

在一次近端计算里，可能同时出现两类误差：返回的向量只近似属于算子，而代回近端等式后还有残差。把两种误差都当成一个固定公差，可能在接近解时让某一步走错方向。本章先算出不同图点的误差怎样合并，再把局部误差和这一步想走的距离相比，得到一条仍能控制迭代的下降式。

## 19.1 多份近似图点可以平均，但误差不只是平均

沿用上一章的 Hilbert 空间与极大单调算子。设 $u_i\in A^{\varepsilon_i}(x_i)$，取有限份非负权 $\alpha_i$ 且和为一，写 $\bar x=\sum_i\alpha_i x_i,\ \bar u=\sum_i\alpha_i u_i$。

**命题 19.1（扩大证书的输运）。** 定义
$$
\bar\varepsilon=\sum_i\alpha_i\bigl(\varepsilon_i+\langle x_i-\bar x,u_i-\bar u\rangle\bigr).
\tag{19.1}
$$
则 $\bar\varepsilon\ge0$，且 $\bar u\in A^{\bar\varepsilon}(\bar x)$。纠正项符号不固定，所以不能普遍省略它。

**证明。** 对任一图点 $(y,v)$，逐项展开后，两个单偏差和都消失，得到
$$
\langle\bar x-y,\bar u-v\rangle+\bar\varepsilon
=\sum_i\alpha_i\left[\langle x_i-y,u_i-v\rangle+\varepsilon_i\right]\ge0.
$$
若 $\bar\varepsilon<0$，则左端的配对差对所有图点严格正且有正下界，于是 $(\bar x,\bar u)$ 可与图保持单调。极大性迫使它属于图；以它自身作测试便矛盾。故额度非负，所写不等式就是扩大条件。取 $A=I$、两个真图点 $(0,0),(2,2)$ 等权，纠正项为一；另一例取两份额度都为一的近似点 $(0,2),(2,0)$，纠正项反为负一。若要看省略后真的会失效，可取 $A=\partial|\cdot|$ 的图点 $(0,0),(2,1)$；等权平均 $(1,1/2)$ 不在图上，而单纯平均额度是零。

## 19.2 用两个读数控制与精确近端点的距离

设 $\lambda>0$、输入为 $x$，近似计算给 $u\in A^\varepsilon(y)$，闭合残差记为 $r=y+\lambda u-x$。

**命题 19.2（近端距离证书）。** 若 $x^\sharp=J_{\lambda A}x$ 是第四章的精确预解点，则
$$
\|y-x^\sharp\|\le\frac{\|r\|+\sqrt{\|r\|^2+4\lambda\varepsilon}}{2}.
\tag{19.2}
$$
当闭合完全精确（$r=0$）时，只剩 $\sqrt{\lambda\varepsilon}$，其量级一般不能减掉。

**证明。** 精确点的图配对为 $v^\sharp=(x-x^\sharp)/\lambda\in A(x^\sharp)$。用它检验近似图点，得到 $-\varepsilon\le\langle y-x^\sharp,u-v^\sharp\rangle=\lambda^{-1}[\langle y-x^\sharp,r\rangle-\|y-x^\sharp\|^2]$。从而 $d=\|y-x^\sharp\|\ge0$ 满足 $d^2-\|r\|d-\lambda\varepsilon\le0$，取其非负根即得结论。第 19.2 题给出 $r=0$ 时取等的例子。

## 19.3 按计划位移约束误差，并用校正点更新

令 $Z=A^{-1}(0)$ 非空，选相对容差 $0\le\sigma<1$。给定当前点 $x$，选 $\lambda>0$ 与 $y,u,\varepsilon$，使
$$
u\in A^\varepsilon(y),\qquad \|\lambda u+y-x\|^2+2\lambda\varepsilon\le\sigma^2\|y-x\|^2 .
\tag{19.3}
$$
更新点取 $x^+=x-\lambda u$，不是直接取近似点 $y$。若闭合残差恰为零，这两点才重合。

**定理 19.3（相对误差步骤的距离下降）。** 对每个 $z\in Z$，
$$
\|x^+-z\|^2\le\|x-z\|^2-(1-\sigma^2)\|y-x\|^2.
\tag{19.4}
$$
因此有限维时，若反复按此法取步、且 $\lambda_k\ge\lambda_{\min}>0$，则从任意 $x_0$ 出发全列收敛到 $Z$ 中某点。

**证明。** 由扩大检验 $\langle y-z,u\rangle\ge-\varepsilon$。展开 $\|x^+-z\|^2$，把 $x-z=(y-z)+(x-y)$，得到
$$
\|x^+-z\|^2\le\|x-z\|^2+2\lambda\varepsilon+\|\lambda u+y-x\|^2-\|y-x\|^2.
$$
代入相对误差条件得到式（19.4）。精确近端点取 $\varepsilon=0$ 可满足式（19.3），所以此条件在理论上并不妨碍取步。

沿迭代，式（19.4）表明对每个解的距离不增加，也给 $\sum_k\|y_k-x_k\|^2<\infty$。因此 $y_k-x_k\to0$。由相对误差式，$\|\lambda_k u_k\|\le(1+\sigma)\|y_k-x_k\|$，且 $2\lambda_k\varepsilon_k\le\sigma^2\|y_k-x_k\|^2$；步长下界使 $u_k,\varepsilon_k$ 都趋零。在有限维，任选有界迭代的一个收敛子列 $x_{k_j}\to z_*$，沿它对式（18.3）中每个固定图点取极限，知 $(z_*,0)$ 与全图单调相容；极大性给 $z_*\in Z$。所有迭代点到 $z_*$ 的距离不增加，且有子列趋于零，所以全列也趋于它。

若只跑了有限步，由式（19.4）求和即可挑一个位移最小的步，得到小残差与小扩大额度，而不必宣称所有近似点都同样精确。

## 习题

[本章习题解答](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 对 $A=I$ 在实数轴上的两对点 $(0,2),(2,0)$，令各自额度为一，求等权输运额度，并直接检验平均点。再对两对真图点 $(0,0),(2,2)$ 求输运额度，判断公式给出的额度是否总是最小的。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 令 $A=I$、$\lambda=1$、$x=0$，取 $y=s,u=-s,\varepsilon=s^2$。验证扩大检验和闭合残差；核对命题 19.2 的距离上界是否取到。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 在实数轴上令 $A=I$、$\lambda=1$、$\sigma=1/2$、$x\ne0$。令 $y=(1+\theta)x/2$、$u=y$。允许何种 $\theta$ 才符合相对误差条件？相应的 $x^+/x$ 范围如何？

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 在 $A=I$ 的一维问题里，取精确近端步，$\lambda_k=2^{-k-1}$（$k=0,1,\ldots$）。证明任意非零初值的迭代不能收敛到零，指出这一例和定理 19.3 的条件有何差别。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 设已运行 $N$ 步，$\lambda_k\ge\lambda_{\min}>0$，且已知一个解 $z$，令 $D=\|x_0-z\|$。从前 $N$ 步里挑一个指标，同时给出 $\|u_k\|$ 与 $\varepsilon_k$ 的显式上界，每个上界都写出 $N,\lambda_{\min},\sigma,D$ 的依赖。

</div>
