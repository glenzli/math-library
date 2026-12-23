# 第五十八章：从链复形重建单纯群：Dold–Kan 对应

归一化只留下若干面的交核；若不知道怎样把面和退化添回去，这看起来不像一种可逆编码。上一章把每个退化分量标成一个保序满射。本章反过来，先按所有这样的满射复制链群，再追踪一个单纯映射究竟删掉了哪些值。结果只有「不删」「只删零」「其它删除」三种传递规则，而两次连续删零恰用到链微分平方为零。

## 58.1 由链群生成每层，再用微分规定脸面

沿用[上一章](57_normalized_simplicial_chains_and_degeneracies.md)的宇宙与单纯对象约定。在 $\mathbf{Ch}_{\ge0}(\mathbf{Ab}_{\mathcal U})$ 中，对象是非负次数链复形 $(C_k,\partial_k)$（$C_{-1}=0$），态射是与微分交换的次数零同态族。这一普通范畴在 $\mathcal V$ 层小、局部 $\mathcal U$-小。用
$$
\Gamma(C)_n=\bigoplus_{\pi:[n]\twoheadrightarrow[k]} C_k
\tag{58.1}
$$
定义第 $n$ 层。为区分相同群的不同份数，称该坐标为「$\pi$ 项」，不会把 $\pi$ 当成群里的元素。

**定义 58.1.** 对 $\alpha:[m]\to[n]$，在 $\pi$ 项上借助唯一的保序满射—单射分解
$$
\pi\circ\alpha=\iota\circ\tau,\qquad
\tau:[m]\twoheadrightarrow[\ell],\quad
\iota:[\ell]\hookrightarrow[k],
$$
将坐标送到第 $m$ 层的 $\tau$ 项，且只在下列三个情形之一应用相应群同态 $J_C(\iota):C_k\to C_\ell$：
$$
J_C(\iota)=
\begin{cases}
\operatorname{id}_{C_k},&\iota\text{ 是恒等},\\
\partial_k,&\iota\text{ 恰好遗漏 }0,\\
0,&\text{其他情形}.
\end{cases}
\tag{58.2}
$$
在第二行，$\ell=k-1$。若有不同坐标映到同一 $\tau$ 项，按群的加法叠加。而链映射 $g:C\to C'$ 在每个 $\pi$ 项就用 $g_k$，它和 (58.2) 的各行交换。

**命题 58.2.** (58.1)–(58.2) 定义了函子 $\Gamma:\mathbf{Ch}_{\ge0}(\mathbf{Ab}_{\mathcal U})\to\operatorname{Fun}(\Delta^{\operatorname{op}},\mathbf{Ab}_{\mathcal U})$。

**证明.** 恒等映射不给满射改变像，所以诱导恒等。给 $\beta:[q]\to[m]$，先分解 $\pi\alpha=\iota\tau$，再分解 $\tau\beta=\iota'\tau'$，则 $\pi\alpha\beta=(\iota\iota')\tau'$ 已为正确分解。在坐标上需要检查 $J_C(\iota\iota')=J_C(\iota')J_C(\iota)$。若一边的嵌入为恒等，两侧按定义相同。若两个嵌入都非恒等，则合成至少遗漏两个位置，左边为零。右边或者有一个因子已经为零，或者是两次连续链微分，仍然为零。故结构映射复合相容，并且方才的逐坐标链映射给出自然变换及其函子性。

## 58.2 归一化恰好读回恒等满射的坐标

**定理 58.3（阿贝尔群的 Dold–Kan 对应）.** 归一化函子 $C^{\mathrm{nor}}$ 与 $\Gamma$ 是互逆的范畴等价，具体有自然同构
$$
C^{\mathrm{nor}}(\Gamma(C))\cong C,\qquad
\Gamma(C^{\mathrm{nor}}(X))\cong X .
$$

**证明.** 先取 $\Gamma(C)$。在第 $n$ 层的恒等满射项上，应用任何第 $i$ 个面 $d_i$（$i\ge1$）时，分解中的嵌入遗漏 $i$，故 (58.2) 给零；对第零面，得到下一层恒等项里的 $\partial_n$。因此恒等项嵌入归一化链，且微分正确。退化映射对应在满射前预复合一个 $\sigma^j$，产生非恒等满射，群同态为恒等。任一非恒等满射又可先写成一个 $\sigma^j$ 再作较低层的满射，所以这些项合起来恰是退化子群。由上一章的分裂，归一化子群与恒等项都是同一退化子群的补群，且恒等项已经包含在归一化子群里，故二者相等。这证明第一个同构，且逐坐标对链映射自然。

再取任意单纯群 $X$。候选映射在第 $n$ 层就是 (57.2)，将归一化的 $\pi$ 项通过 $X(\pi)$ 送进 $X_n$，因而逐层是同构。要检查它与 $\alpha:[m]\to[n]$ 相容，对归一化元素 $x$ 有
$$
X(\alpha)X(\pi)(x)=X(\pi\alpha)(x)
=X(\tau)X(\iota)(x).
$$
若 $\iota$ 恒等或仅遗漏零，后式正合 (58.2)。否则 $\iota$ 漏掉至少一个正位置 $j$，可写成 $\delta^j\circ\iota''$，因而 $X(\iota)(x)=X(\iota'')d_j x=0$。这就校验了所有结构映射。候选映射本身由 $X(\pi)$ 组装，对 $X$ 的态射自然；逐层同构也给出单纯对象的同构，从而得到第二个同构。

这是普通范畴之间的等价，而不是只在取同调后才成立的等价。证明中的线性加法和直和不可省略，故此处没有声称任意单纯集合能由链复形恢复。一般阿贝尔范畴的陈述可对读 [Stacks Project 的 Dold–Kan 定理](https://stacks.math.columbia.edu/tag/019G)；本文只用阿贝尔群的元素证明。早期的链复形与单纯模比较见 [Dold（1958）](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/dold6.pdf#page=2)。

## 58.3 在低次数检查看见了什么

令复形只在次数 $1,0$ 非零，取 $C_1=C_0=\mathbb Z$，$\partial_1$ 为乘整数 $a$。在次数一有常值满射与恒等满射两项，所以 $\Gamma(C)_1=\mathbb Z\oplus\mathbb Z$。若把前者的坐标写成 $x$、后者写成 $z$，则
$$
d_0(x,z)=x+az,\qquad d_1(x,z)=x.
$$
因此 $z$ 方向就是归一化部分，而第零面读取了原微分。这也说明，光数清每层生成元不够：改变 $a$ 不变更任何一层作为群的同构型，却改变了这些群之间的面映射。

## 练习

[查看本章题解](SOLUTIONS.md#第五十八章)

<div data-mb-exercise="ct-58-1">

**练习 58.1.** 若 $C$ 只在零次等于 $G$，计算 $\Gamma(C)$ 的所有结构映射，并验证其归一化。

</div>

<div data-mb-exercise="ct-58-2">

**练习 58.2.** 沿用 §58.3 的两项复形。令次数二的三个非零坐标依次对应常值满射、$\sigma^0=(0,0,1)$、$\sigma^1=(0,1,1)$。计算次数二的三个面，以及从次数一到次数二的两个退化。

</div>

<div data-mb-exercise="ct-58-3">

**练习 58.3.** 若 $C_2=G$ 而其他次数均为零，写出 $\Gamma(C)_0,\ldots,\Gamma(C)_3$。哪些坐标是退化的，哪一层才有非零的归一化群？

</div>

<div data-mb-exercise="ct-58-4">

**练习 58.4.** 在次数 $2,1,0$ 各取 $\mathbb Z$，并把两条候选微分都设为恒等。这不是链复形。把 (58.2) 硬套在这个例子上，找出一条失败的单纯恒等式。

</div>

<div data-mb-exercise="ct-58-5">

**练习 58.5.** 比较零复形与只在次数一到零有 $\mathbb Z\xrightarrow{\operatorname{id}}\mathbb Z$ 的复形。它们有相同同调，应用 $\Gamma$ 后是否同构？解释这和定理 58.3 不冲突。

</div>
