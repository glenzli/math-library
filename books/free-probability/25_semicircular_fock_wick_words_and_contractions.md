# 第二十五章　词的相乘，为什么会从两端消去相配的张量

在自由半圆变量中，一个三次多项式可能同时含有一次与三次成分。按普通幂次分类会掩盖这种区别，例如同一个半圆变量的三次幂与它的一次幂并不迹正交。我们希望找到一种逐字母构造的多项式，恰好去掉低次部分，同时也不必预先知道所有混合矩。完整 Fock 空间给出了这种构造：把每个有序词变成一个算子，乘法只允许相邻两词在接缝处按反向顺序配对消去。由此不靠抽象存在定理，就能直接看出迹正交等级及自由性。

## 25.1 左创造、左湮灭与正规次序

设 $H$ 为非零有限维实内积空间，$K=H\otimes_{\mathbb R}\mathbb C$ 为其复化，复内积取第二项线性。定义完整 Fock 空间
$$
\mathcal F(K)=\mathbb C\Omega\oplus\bigoplus_{n\ge1}K^{\otimes n}.
$$
$\Omega$ 为单位真空向量。记 $\ell(h)$ 为左创造算子：$\ell(h)\Omega=h$，对正长度张量 $\ell(h)(v_1\otimes\cdots\otimes v_m)=h\otimes v_1\otimes\cdots\otimes v_m$。它的算子范数为 $\|h\|$，其伴随满足
$$
\ell(h)^\ast\Omega=0,\qquad
\ell(h)^\ast(v_1\otimes\cdots\otimes v_m)
=\langle h,v_1\rangle v_2\otimes\cdots\otimes v_m.
$$
空张量解释为 $\Omega$。特别地，$\ell(h)^\ast\ell(k)=\langle h,k\rangle I$，这由每个张量上的直接作用得到。

对实向量 $h\in H$ 令 $s(h)=\ell(h)+\ell(h)^\ast$。它有界且自伴。由第二章的非交叉配对计算，真空期望 $\tau(a)=\langle\Omega,a\Omega\rangle$ 下，$s(h)$ 的奇数阶矩为零，二阶至偶数阶矩为半圆的 Catalan 数乘相应方差的幂：从右往左作用，每次创造增加一个张量，湮灭只能除去最左张量，首次回到真空正好对应一次合法配对的完结。方差为 $\|h\|^2$。本章进一步处理多字母、多向量而非只算单个变量的矩。

记 $\mathcal P$ 为所有 $s(h)$ 生成的含单位复多项式代数。长度为零的 Wick 词定义为 $W(\varnothing)=I$，长度为一的定义为 $W(h)=s(h)$，较长的词递归定义为
$$
W(h_1,\ldots,h_n)=s(h_1)W(h_2,\ldots,h_n)
-\langle h_1,h_2\rangle W(h_3,\ldots,h_n).
\tag{25.1}
$$
其中所有 $h_j$ 起初为实向量。映射按各实变量多线性，随后唯一复线性扩展到 $K^{\otimes n}$；下面仍用 $W$ 记扩展后的映射。不能直接把实向量公式中的 $s(h)$ 自伴性推广到任意复向量。

**定理 25.1（正规次序）。** 对实向量词，递归（25.1）等价于
$$
W(h_1,\ldots,h_n)=
\sum_{k=0}^{n}\ell(h_1)\cdots\ell(h_k)
\ell(h_{k+1})^\ast\cdots\ell(h_n)^\ast .
\tag{25.2}
$$
两侧若有零个创造或湮灭因子，则相应乘积为空乘积。算子作用中最右因子最先作用。

**证明。** $n=0,1$ 时直接成立。对长度 $n-1$ 的正规次序展开左乘 $s(h_1)$。创造部分给出新展开中创造因子数从一到 $n$ 的各项；湮灭部分若遇到至少一个创造因子，就从左端提取 $\ell(h_1)^\ast\ell(h_2)=\langle h_1,h_2\rangle I$。这些项的剩余和恰为长度 $n-2$ 的展开，正好被（25.1）减去。若原项没有创造因子，左乘 $\ell(h_1)^\ast$ 后保留的是新展开中全湮灭的一项。加起来就是（25.2），归纳完毕。

任意含湮灭的正规项作用在真空上时，其最右湮灭因子立即给零。故
$$
W(h_1,\ldots,h_n)\Omega=h_1\otimes\cdots\otimes h_n.
\tag{25.3}
$$
这既说明 Wick 词去掉了所有低层真空向量，也使同一个等级内的内积计算化为普通张量内积。由取伴随并反转每个乘积的因子顺序，还得到 $W(h_1,\ldots,h_n)^\ast=W(h_n,\ldots,h_1)$；复线性扩展后，伴随对应反转再共轭。

## 25.2 真空为什么足以区分左算子

只知道两个算子在真空上的作用相同，通常不足以推出算子相同。这里却有足够的右侧算子把真空送向任意位置。

定义右创造 $r(k)$：在张量右端添加 $k$，其伴随移去右末因子并取内积。令 $s_{\mathrm R}(k)=r(k)+r(k)^\ast$，$k\in H$。设 $P_\Omega$ 为真空的正交投影。

**引理 25.2（真空分离性）。** 左 $s(h)$ 与右 $s_{\mathrm R}(k)$ 对易。若 $a$ 属于 $\mathcal P$，或其算子范数闭包，且 $a\Omega=0$，则 $a=0$。

**证明。** 两个创造算子对易，两个湮灭算子取伴随也对易。对非空张量，左湮灭与右创造的次序交换不改变结果；在真空上，先右创造再左湮灭给 $\langle h,k\rangle\Omega$，反次序为零。因此
$$
[\ell(h)^\ast,r(k)]=\langle h,k\rangle P_\Omega,\qquad
[\ell(h),r(k)^\ast]=-\langle h,k\rangle P_\Omega.
$$
第二式来自取伴随，实向量内积为实数。两项抵消，故左右 $s$ 对易。右多项式作用在真空产生的线性空间包含所有实简单张量：从空张量出发归纳，右 $s$ 在已有的 $m$ 阶张量上加长一阶，另给一个已知的 $m-1$ 阶项；减去后者便得到所需长张量。复线性张成以后稠密。任意 $a$ 与右多项式 $b$ 对易；若 $a\Omega=0$，则 $ab\Omega=ba\Omega=0$。由于 $a$ 有界，它在稠密子空间上为零便处处为零。对易关系在范数极限下仍成立，所以证明也覆盖范数闭包。

## 25.3 两个词如何相乘

对两个实向量词 $u=(h_1,\ldots,h_n)$、$v=(k_1,\ldots,k_m)$，定义其 $r$ 重接缝收缩为
$$
C_r(u,v)=
\left(\prod_{j=1}^r\langle h_{n+1-j},k_j\rangle\right)
(h_1\otimes\cdots\otimes h_{n-r}\otimes
k_{r+1}\otimes\cdots\otimes k_m),
\tag{25.4}
$$
其中 $0\le r\le\min(n,m)$。右边是长度 $n+m-2r$ 的张量，而不是标量，除非长度为零。

**定理 25.3（接缝乘法）。** 对上述两词，
$$
W(u)W(v)=\sum_{r=0}^{\min(n,m)}W(C_r(u,v)).
\tag{25.5}
$$
标量张量按 $W(c\Omega)=cI$ 解释。

**证明。** 先在真空上作用。由（25.3），第二个 Wick 词把真空送到 $v$ 的张量。第一个词的（25.2）中，若有 $r$ 个湮灭因子，它们从右向左依次消去 $k_1,\ldots,k_r$，内积的配对顺序正是 $h_n$ 对 $k_1$、$h_{n-1}$ 对 $k_2$，直到最后一对。若 $r>m$，必将对真空再湮灭一次而得到零；否则其余创造因子添上 $h_1,\ldots,h_{n-r}$。这给出（25.4）之和。右边在真空上给出同样的张量和；两边均为左多项式，由引理 25.2 可知算子相等。

这个结果没有任意挑选两个字母消去的自由。一旦选择收缩数，消去位置全部由接缝决定。若 $e_1,e_2$ 为标准正交向量，则
$$
W(e_1,e_2)W(e_2,e_1)
=W(e_1,e_2,e_2,e_1)+W(e_1,e_1)+I.
$$
中间项来自一次收缩，常数来自两次收缩。若第二词换为 $W(e_1,e_2)$，第一个收缩已因两端正交而为零，于是只能直接拼接。

## 25.4 迹、自由性与各阶正交分解

**定理 25.4（迹正交等级）。** 真空期望在 $\mathcal P$ 及其算子范数闭包 $\mathcal A$ 上为忠实迹。对于不同的复张量等级 $\xi\in K^{\otimes n}$、$\eta\in K^{\otimes m}$，
$$
\tau(W(\xi)^\ast W(\eta))=
\begin{cases}
\langle \xi,\eta\rangle,&n=m,\\
0,&n\ne m.
\end{cases}
\tag{25.6}
$$
迹平方空间 $L^2(\mathcal A,\tau)$ 与 $\mathcal F(K)$ 通过 $a\mapsto a\Omega$ 等距同构。

**证明。** 迹的正性与归一化来自单位向量期望。对实词 $W(u),W(v)$，只有（25.5）的常数项能贡献真空期望；仅当 $n=m$，且 $r=n$ 时出现，值为 $\prod_{j=1}^n\langle h_{n+1-j},k_j\rangle$。互换两个词后，重新排列这些实内积，值不变。Wick 词张成 $\mathcal P$：它们包含单位与 $s(h)$，且其线性张成由（25.5）封闭于乘法。双线性延拓便得到 $\tau(ab)=\tau(ba)$，再由范数连续性推广到 $\mathcal A$。若 $\tau(a^\ast a)=0$，则 $a\Omega=0$，引理 25.2 说明 $a=0$，所以迹忠实。

直接按 Hilbert 空间内积计算 $\tau(W(\xi)^\ast W(\eta))=\langle W(\xi)\Omega,W(\eta)\Omega\rangle$，用（25.3）及复线性即得（25.6）。映射 $a\mapsto a\Omega$ 依定义等距，Wick 向量张成稠密子空间，因此延拓后的等距映射是满射。

**推论 25.5（正交子空间生成自由代数）。** 若 $H_1,\ldots,H_d$ 为 $H$ 中逐对正交的实线性子空间，则各 $\{s(h):h\in H_j\}$ 生成的含单位多项式代数彼此自由。

**证明。** 每个子代数的中心化元素都是属于该子空间的正长度 Wick 词的线性组合，这从定理 25.4 的张成和常数项判断得到。交替取自不同子空间的中心化元素相乘，逐项展开后，每个相邻接缝两侧向量正交，故（25.5）只有 $r=0$。继续相乘就得到一批正长度的拼接词，取迹全为零。这正是自由性的中心化交替乘积定义。

单一单位向量 $e$ 时，写 $X=s(e)$、$W_n=W(e,\ldots,e)$，公式退化为 $W_n=XW_{n-1}-W_{n-2}$，其中 $W_0=I,W_1=X$。因此 $W_n=U_n(X/2)$，$U_n$ 为第二类 Chebyshev 多项式，且在标准半圆迹下正交归一。多变量情况下正交的是有序张量等级，而不是交换多项式的普通单项式。这套结构将在下一章给出一个精确作用于各等级的半群。

### 参考阅读

Bożejko、Kümmerer、Speicher，[q-Gaussian processes: non-commutative and classical aspects](https://arxiv.org/abs/funct-an/9604010)；Effros、Popa，[Feynman diagrams and Wick products associated with q-Fock space](https://arxiv.org/abs/math/0303045)。本章只证明完整 Fock 空间（参数为零）的结论，不把这里的接缝规则直接用于非零变形参数。

## 习题

<div data-mb-exercise="ch25-ex01">

展开 $W(h,k)$ 和 $W(h,k,l)$ 为 $s$ 的多项式；解释三次词为何只需要减去两项，其中不包含把首尾配对的单独项。

</div>

<div data-mb-exercise="ch25-ex02">

设 $e_1,e_2$ 正交归一。分别计算 $W(e_1,e_2)W(e_2,e_1)$ 和 $W(e_1,e_2)W(e_1,e_2)$，求二者的迹。

</div>

<div data-mb-exercise="ch25-ex03">

记 $a=W(e_1,e_2)$、$b=W(e_2,e_1)$。求 $a^\ast,b^\ast$，计算 $\tau(a^\ast a),\tau(b^\ast b),\tau(a^\ast b),\tau(ab)$。说明为何最后两个量不同。

</div>

<div data-mb-exercise="ch25-ex04">

对单位向量 $e$ 写出 $W_0,W_1,W_2,W_3,W_4$ 为 $X=s(e)$ 的多项式，并由正交性再求 $\tau(X^4)$、$\tau(X^6)$。

</div>

<div data-mb-exercise="ch25-ex05">

设 $X=s(e_1),Y=s(e_2)$，其中 $e_1,e_2$ 正交归一。计算 $\tau(XYXY)$、$\tau(XY^2X)$ 与 $\tau((XY+YX)^2)$；不要把 $X,Y$ 当成可交换独立变量。

</div>
