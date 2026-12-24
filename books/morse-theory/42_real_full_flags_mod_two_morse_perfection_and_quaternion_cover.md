# 第四十二章　实完整旗的下降方向只有一维，为什么模二 Morse 复形仍然完美

此前复旗和四元数旗的迹高度具有偶数 Morse 指标，因此相邻临界点之间根本没有通常的 Morse 微分。然而将标量域改成实数，原来每一对方向的两维或四维切空间都缩成了一维，奇数指标不能避免。此时要证明 Morse 函数仍能精确读出某种系数下的 Betti 数，就必须提供独立的上同调计算。本章用实射影丛塔计算完整实旗的模二环，再用逆序数核对全部临界点数据；最后借三条实直线的旗展示整数系数中确实会保留模二看不出的有限阶现象。

## 42.1 完整实旗与对称矩阵的轨道

设 $\mathcal F_n(\mathbb R)$ 为所有旗

$$
0=F_0\subset F_1\subset\cdots\subset F_n=\mathbb R^n,\qquad \dim F_i=i.
$$

取标准 Euclidean 内积，每个 $F_i$ 可拆成之前旗空间和与其正交的一维差，因此完整旗等价于有序正交直线分解 $L_1\oplus\cdots\oplus L_n=\mathbb R^n$。给每根直线选单位向量构成正交矩阵，若矩阵行列式为负，只将其中一列反号即可改成特殊正交矩阵。因此

$$
\mathcal F_n(\mathbb R)=SO(n)/D_n,\qquad
D_n=\{\operatorname{diag}(\epsilon_1,\ldots,\epsilon_n):\epsilon_i=\pm1,\ \prod_i\epsilon_i=1\}.
$$

$D_n$ 是有限群，所以该旗是紧连通光滑闭流形（$n=1$ 时是点），维数为 $\dim SO(n)=n(n-1)/2$。对于实数 $\mu_1<\cdots<\mu_n$，将 $L_j$ 指定特征值 $\mu_j$，就把旗识别成实对称矩阵 $D=\operatorname{diag}(\mu_1,\ldots,\mu_n)$ 的正交共轭轨道。反向识别由谱投影的 Lagrange 插值多项式给出，故光滑。

取 $A=\operatorname{diag}(a_1,\ldots,a_n)$，$a_1<\cdots<a_n$，考虑与[第三十章](30_full_flag_morse_indices_and_inversions.md)同形式的高度

$$
f(X)=-\operatorname{tr}(AX).
$$

在候选点 $X$ 上，以实反对称矩阵 $K$ 产生曲线 $X(t)=e^{tK}Xe^{-tK}$。一阶导数为 $-\operatorname{tr}([X,A]K)$，若对所有 $K$ 都零，取 $K=[X,A]$（反对称），得到平方的负迹就是 Frobenius 范数平方，只能 $[X,A]=0$。反向显然成立。故全部 $n!$ 个临界点正为

$$
X_\sigma=\operatorname{diag}(\mu_{\sigma(1)},\ldots,\mu_{\sigma(n)}),\qquad \sigma\in S_n.
$$

不同临界点可以拥有相同的临界值；这不影响临界点是否非退化及 Morse 指标。若需要 Morse 临界值互异，可以选择一般的严格有序权重 $a_i$（排除有限个线性等式即可）。

## 42.2 Hessian 逆序数现在只贡献一次

在临界点令 $x_i=\mu_{\sigma(i)}$。所有独立切方向由 $K_{ij}$（$i<j$）给出，这次每个非对角位置仅有一个实数参数。求二阶变分，

$$
\left.\frac{d^2}{dt^2}f(e^{tK}X_\sigma e^{-tK})\right|_{t=0}
=2\sum_{i<j}(a_j-a_i)(x_j-x_i)K_{ij}^2.
\tag{42.2}
$$

例如只取某一组 $i,j$ 作平面旋转，原两对角元 $x_i,x_j$ 在角度 $tK_{ij}$ 下以 $\cos^2$、$\sin^2$ 权重混合，代入迹式立即给该项；对一般 $K$，二阶项为 $-\operatorname{tr}(A[K,[K,X_\sigma]])$，其对角分量只含 $K_{ij}K_{ji}=-K_{ij}^2$，所以各对间没有交叉项。

因 $a_j-a_i>0$ 且所有 $x_i$ 互不相同，每个系数非零，临界点均非退化，所得是 Morse 函数。负方向当且仅当 $\sigma(i)>\sigma(j)$，故指标为

$$
\boxed{\operatorname{ind}(X_\sigma)=\operatorname{inv}(\sigma).}
\tag{42.3}
$$

将 $n$ 插入已有的 $(n-1)$ 元排列，它与其他元素形成的逆序数恰可遍历 $0,\ldots,n-1$ 各一次。故全部临界点按指标计数的多项式为

$$
M_n(t)=\sum_{\sigma\in S_n}t^{\operatorname{inv}(\sigma)}
=\prod_{j=1}^n(1+t+\cdots+t^{j-1}).
\tag{42.4}
$$

这里包含奇数指标，不能像复旗那样以“所有指标都是偶数”为理由直接断言微分为零。需要独立计算 Betti 数。

## 42.3 实射影丛塔给出模二上同调

在本节统一取系数域 $\mathbb F_2$。令 $\mathcal F_n^{(j)}$ 记录旗前 $j$ 层，依次忘去最后一层得到实射影丛 $\mathbb P(E)$，其中 $E=\underline{\mathbb R}^n/F_{j-1}$ 秩为 $r=n-j+1$，纤维是 $\mathbb{RP}^{r-1}$。记第 $j$ 条商线丛为 $L_j$，其第一 Stiefel–Whitney 类为 $x_j=w_1(L_j)\in H^1$，在各纤维上限制为实射影空间的标准一次生成元。因此 Leray–Hirsch 定理给新层上同调作为前一层上同调模具有基 $1,x_j,\ldots,x_j^{r-1}$。这是使用实射影空间模二上同调的标准计算 $H^*(\mathbb{RP}^{r-1};\mathbb F_2)=\mathbb F_2[x]/(x^r)$ 的地方；换成整数系数便不能仍作相同断言。

由商线丛再商得秩 $r-1$ 的 $\pi^*E/L_j$，最高的第 $r$ 个 Stiefel–Whitney 类为零。Whitney 乘法公式给

$$
0=w_r(\pi^*E/L_j)=x_j^r+w_1(E)x_j^{r-1}+\cdots+w_r(E),
$$

这里所有负号在模二消失。对形式变量 $z$，总类多项式为 $w(E;z)=\prod_{i<j}(1+x_i z)^{-1}$，从而这一首一式就是完全齐次对称多项式关系 $h_{n-j+1}(x_1,\ldots,x_j)=0$。逐层计算不仅给出乘法，还给加法基

$$
x_1^{e_1}\cdots x_n^{e_n},\qquad 0\le e_j<n-j+1.
\tag{42.5}
$$

特别地，模二 Poincaré 多项式恰为 (42.4) 中的 $M_n(t)$。若只用一次类生成元表达整个上同调环，由全部商线的和（可借助内积正交分解）为平凡实 $n$ 维丛，得到

$$
\boxed{
H^*(\mathcal F_n(\mathbb R);\mathbb F_2)
\simeq
\mathbb F_2[x_1,\ldots,x_n]/(e_1(x),\ldots,e_n(x)),\qquad |x_j|=1.
}
\tag{42.6}
$$

其中 $e_i$ 是初等对称多项式。为证明没有额外关系，注意这些生成元确实生成整个环（射影丛塔已经证明），且模初等关系有 $\prod_{i=1}^n(1+x_i z)=1$。因此 $\prod_{i\le j}(1+x_i z)^{-1}=\prod_{i>j}(1+x_i z)$，其次数超过 $n-j$ 的系数皆零，尤其 $h_{n-j+1}(x_1,\ldots,x_j)=0$。这些首一关系允许依次从最后的变量开始，将每个指数约减到 (42.5) 的范围，所以商环至多维数 $n!$。它又满射到经 Leray–Hirsch 得确切维数 $n!$ 的上同调，故该满射必为同构。

由 Morse 理论的 Morse 链复形，对于合适的 Morse–Smale 度量，指标 $k$ 的临界点数为链群维数 $c_k$，同调维数满足 $b_k=c_k-\operatorname{rank}\partial_k-\operatorname{rank}\partial_{k+1}$。此前得到逐次相等 $b_k=c_k$，两秩非负迫使所有微分为零。所以：

$$
\boxed{\text{实完整旗的迹高度在 }\mathbb F_2\text{ 系数下是完美 Morse 函数。}}
$$

这里不是声称每对指标相邻临界点间没有梯度轨道；而是即使有轨道，加权模二计数所得的微分必须消去。

## 42.4 三维完整实旗的四元数覆盖与整数挠现象

当 $n=3$，$\mathcal F_3(\mathbb R)=SO(3)/D_3$，其中 $D_3$ 由恒等以及绕三个坐标轴的 $\pi$ 旋转组成。单位四元数群 $S^3$ 通过共轭作用在纯虚四元数 $\mathbb R^3$ 上给 $SO(3)$ 的双覆盖，核 $\{\pm1\}$。绕三坐标轴的 $\pi$ 旋转各由相应单位虚四元数 $i,j,k$ 或其负号给出。因此 $D_3$ 在四元数覆盖中的原像恰是

$$
Q_8=\{\pm1,\pm i,\pm j,\pm k\}.
$$

复合覆盖 $S^3\to SO(3)\to\mathcal F_3(\mathbb R)$ 以 $Q_8$ 右乘为甲板变换（视变换群乘法约定可取逆元），且 $S^3$ 单连通，故 $\pi_1(\mathcal F_3(\mathbb R))\simeq Q_8$。其交换化为 $(\mathbb Z/2)^2$：因为 $[i,j]=-1$，交换化杀掉 $-1$ 后，$i,j$ 各成为二阶且独立，其商有四元素。于是

$$
H_1(\mathcal F_3(\mathbb R);\mathbb Z)\simeq(\mathbb Z/2)^2 .
$$

此外一般完整实旗是可平行化的：$SO(n)$ 的左作用以有限稳定子给传递作用，其 Lie 代数的基向量场（由左作用生成）在每一点线性无关，因为该点的稳定子 Lie 代数为零；数量又等于维数。所以这些全局基本向量场组成切丛标架。尤其 $\mathcal F_3(\mathbb R)$ 可定向，整数 Poincaré 对偶和万有系数定理给 $H_2\simeq H^1=0$、$H_3\simeq\mathbb Z$。模二 Betti 多项式却是

$$
(1+t)(1+t+t^2)=1+2t+2t^2+t^3,
$$

正与 Morse 指标数相同。若整数 Morse 微分也全部零，则整数链复形的同调为自由群，不可能产生这份 $H_1$ 的二阶挠。因此完美性必须注明所用系数；这里真实存在整数微分或整系数关系被模二消去的现象（即便没有逐条计数 Morse 轨道，也可由同调逼出这一点）。

## 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 对 $n=4$ 的排列 $\sigma=(3,1,4,2)$，列出所有逆序，求实完整旗的 Morse 指标，并与复完整旗的指标比较。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 展开 $n=4$ 的临界点计数多项式，给出各指标的临界点数、总数及模二 Betti 数。为什么不能直接从指标的奇偶性判断微分？

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 对 $\mathcal F_3(\mathbb R)$，写出 (42.5) 的全部加法基，计算该环中 $x_1^3$、$x_1^2x_2$ 是否非零，并说明顶维次数。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 证明 $Q_8$ 的交换子群恰为 $\{\pm1\}$，指出为何这说明整数 Morse 微分不可能全部为零，而模二微分仍可能全部为零。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 在 $n=2$ 时，明确识别实完整旗、上同调环与临界点数。说明它可用最短的一次实射影丛塔获得，不要求任何高维旗计算。

</div>
