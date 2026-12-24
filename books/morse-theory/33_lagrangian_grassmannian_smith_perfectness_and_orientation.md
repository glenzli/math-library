# 第三十三章　一串镜像固定点，怎样证明 Morse 计数在模二下刚好无损

一个 Morse 函数给出了多少临界点，一般还不能告诉我们留下多少拓扑类；相邻指标间可能出现非零的边界映射。但这个 Lagrange Grassmannian 有一组特别简单的镜像对称。逐个施加对称性，最后只留下上一章的全部符号临界点；模二系数下，固定点空间的 Betti 总数不可能比原空间更多。正是这个反向不等式，让临界点计数从上界变成了等式。

## 33.1 一次对合的 Smith 不等式

只需如下形式：对紧光滑流形 $Y$ 的光滑对合 $\tau$，模二 Betti 总数满足
$$
b(Y^\tau;\mathbb F_2)\le b(Y;\mathbb F_2).
\tag{33.1}
$$
为说明为何要用模二，可用有限光滑群作用的等变三角剖分定理作输入，再作一次重心细分。这样一个单形若被 $\tau$ 集合地固定，则其顶点来自不同维数的旧单形，不能互换，所以它被逐点固定。固定点空间由所有这些单形组成子复形。

在模二链复形 $C$ 上置 $T=1+\tau$、$I=\operatorname{im}T$、$K=\ker T$。未固定的单形成对出现，其和生成 $I$；固定单形则生成 $C(Y^\tau;\mathbb F_2)$。于是 $K=I\oplus C(Y^\tau;\mathbb F_2)$，不仅逐次成立，而且两个直和项都对边界封闭。短正合列
$$
0\longrightarrow K\longrightarrow C\xrightarrow{T} I\longrightarrow0
$$
的同调长正合列给 $\dim H_j(K)\le\dim H_j(C)+\dim H_{j+1}(I)$。对次数求和，再用 $b(K)=b(I)+b(Y^\tau;\mathbb F_2)$，消去 $b(I)$ 就得 (33.1)。若直接换成整数，两个成对基向量在核中的关系与这里不同，不能照抄证明。

## 33.2 把所有符号临界点同时固定

在[对称酉矩阵模型](32_lagrangian_grassmannian_trace_and_weighted_indices.md)上，令 $D_j$ 为第 $j$ 个对角元是 $-1$、其余为 $1$ 的矩阵，考察
$$
\tau_j(S)=D_j S D_j,\qquad \kappa(S)=\bar S .
$$
它们都平滑且两两交换。若 $S$ 被所有 $\tau_j$ 固定，非对角元必须为零；再要求被 $\kappa$ 固定，得到对角元各为 $\pm1$ 的 $2^n$ 个矩阵。它们正好就是上一章的临界点。由于对合交换，可以依次限制在之前的固定点空间；这些固定点空间仍是紧光滑子流形（可能不连通），例如用对合不变的黎曼度量和指数图可见。反复应用 (33.1)，得到 $b(\Lambda_n;\mathbb F_2)\ge2^n$。

另一方面，Morse 不等式逐次给出 $b_j(\Lambda_n;\mathbb F_2)\le m_j$，而上一章的临界点总数为 $2^n$。把各次不等式相加后两侧只能等高，所以逐次都取等：
$$
P_{\Lambda_n}(t;\mathbb F_2)=\prod_{j=1}^n(1+t^j).
\tag{33.2}
$$
这称为模二完美性。它给出模二的维数，并未求出整系数的挠群或杯积。

## 33.3 回到同一平面，切空间方向是否也回来

在标准 Lagrange 平面处，切空间可识别为实对称矩阵 $\operatorname{Sym}_n(\mathbb R)$。稳定子 $Q\in O(n)$ 对它的作用为 $B\mapsto Q B Q^{\mathsf T}$。若 $Q$ 是第一坐标的反射，只有 $n-1$ 个与第一坐标混合的非对角方向换符号；对 $\mathrm{SO}(n)$，作用行列式由连通性恒为正（$n=1$ 时它只含单位元）。因此这个切空间作用的符号为
$$
(\det Q)^{n-1}.
\tag{33.3}
$$
沿一条闭路连续选酉标架，终点形如 $U(1)=U(0)Q$。若以 $\det(U)^2$ 的绕数为 $\mu$，连续行列式辐角增量为 $\pi\mu$，故 $\det Q=(-1)^\mu$。所以切空间沿此闭路的定向变化为 $(-1)^{(n-1)\mu}$。闭路 $U(t)=\operatorname{diag}(e^{\pi i t},1,\ldots,1)$ 有 $\mu=1$，故 $\Lambda_n$ 当且仅当 $n$ 为奇数时可定向。这与 (33.2) 没有矛盾：模二的顶次类不要求存在整系数的全局定向。

## 习题

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 从 (33.1) 的链复形论证中解释：一个被对合交换的单形对，对 $I$ 和 $K$ 分别贡献哪条基向量？一个固定单形又贡献在哪里？

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 用 (33.2) 写出 $\Lambda_4$ 的模二 Poincaré 多项式，并核对 Betti 总数和 Euler 数。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 对 $n=2$ 和 $n=3$，分别计算闭路 $U(t)=\operatorname{diag}(e^{\pi it},1,\ldots,1)$ 的 Maslov 绕数及切空间的定向符号。

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 直接按 $\operatorname{Sym}_n(\mathbb R)$ 的标准基验证第一坐标反射的行列式，说明为何不应错误计为翻转 $n$ 个方向。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 从 $U(n)/SO(n)\to U(n)/O(n)$ 得到一个二重覆盖。说明 $n$ 偶时它为何是流形的定向覆盖，$n$ 奇时它又为何不是定向覆盖。

</div>

[查看本章题解](SOLUTIONS.md#第三十三章)
