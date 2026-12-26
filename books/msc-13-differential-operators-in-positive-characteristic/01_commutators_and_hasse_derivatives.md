# 第一章　用交换子定义微分算子的阶

在特征 $p$ 下，通常的导数将 $X^p$ 送到零，再反复求导也不会改变这一点。但是展开 $(X+T)^p$ 时，虽然一次项消失，$T^p$ 的系数仍为 $1$。这个系数提取算子保留了通常导数丢掉的信息。本章用它与乘法运算交换时的变化来判断它是不是微分算子，以及它究竟有多高的阶。

## 1.1 乘法与算子交换时，还剩下第几阶

设 $A$ 是非零交换有幺环，$B$ 是交换 $A$-代数。对 $f\in B$，记 $M_f:B\to B$ 为乘法算子，$M_f(g)=fg$。对 $A$-线性映射 $D:B\to B$，定义交换子
$$
 [D,M_f]=D\circ M_f-M_f\circ D .
$$
组合算子按从右向左的顺序施加。令 $\mathcal D_{-1}=\{0\}$，递归定义 $\mathcal D_r$（$r\ge0$）为所有满足 $[D,M_f]\in\mathcal D_{r-1}$ 对每个 $f\in B$ 成立的 $A$-线性算子。若 $D\in\mathcal D_r$，称它为阶至多 $r$ 的微分算子。若同时 $D\notin\mathcal D_{r-1}$，称其阶恰为 $r$。阶零等价于 $B$-线性，所以每个阶零算子都是 $M_{D(1)}$。

在 $B=A[X]$ 上，通常形式导数 $\partial$ 满足 $[\partial,M_f](g)=(fg)'-fg'=f'g$，所以与每个乘法算子的交换子都是阶零。取 $f=X$ 时，交换子为恒等算子，故 $\partial$ 的阶恰为一。

**命题 1.1（求和、乘系数与复合）。** 各 $\mathcal D_r$ 是加法子群，由乘法算子从左或右复合仍保持 $\mathcal D_r$。这些集合按阶数递增，并且 $\mathcal D_r\circ\mathcal D_s\subseteq\mathcal D_{r+s}$ 对 $r,s\ge0$ 成立。

**证明。** 对阶数归纳。加法与取负和交换子相容，因此每层为加法子群。乘法算子彼此交换，所以
$$
 [M_aD,M_f]=M_a[D,M_f],\qquad [DM_a,M_f]=[D,M_f]M_a .
$$
归纳假设给出两侧乘系数后仍在原阶。因为 $\mathcal D_{-1}\subseteq\mathcal D_0$，再按定义归纳得到各阶递增。为证复合，若一边阶零，用刚证明的乘法算子性质。若 $r,s>0$，则
$$
 [DE,M_f]=D[E,M_f]+[D,M_f]E.
$$
对右边两项使用总阶数更小的情形，得它们都在 $\mathcal D_{r+s-1}$，所以 $DE\in\mathcal D_{r+s}$。$\square$

微分算子的此定义及复合规则见 [The Stacks Project，§10.133，定义 10.133.1 与引理 10.133.2](https://stacks.math.columbia.edu/tag/09CH)。

**引理 1.2（只需逐变量检查）。** 对 $B=A[X_1,\ldots,X_n]$，其中 $n\ge1$，若 $D$ 为 $A$-线性算子且 $[D,M_{X_j}]\in\mathcal D_{r-1}$ 对每个 $j$ 成立，则 $D\in\mathcal D_r$。

**证明。** $A$-线性使 $D$ 与乘系数交换。若两个多项式 $f,g$ 满足所需交换子条件，则
$$
 [D,M_{fg}]=[D,M_f]M_g+M_f[D,M_g]
$$
仍在 $\mathcal D_{r-1}$，由命题 1.1 可知。交换子也对 $f,g$ 的加法相容。于是条件从系数和变量传到每个多项式。对 $r=0$，所用的 $\mathcal D_{-1}=\{0\}$ 同样对两侧复合封闭。$\square$

## 1.2 从平移展开读取 Hasse 导数

写 $\mathbf X=(X_1,\ldots,X_n)$，再取形式变量 $\mathbf T=(T_1,\ldots,T_n)$。对多重指标 $\alpha=(\alpha_1,\ldots,\alpha_n)\in\mathbb N_0^n$，记 $|\alpha|=\sum_i\alpha_i$、$\mathbf T^\alpha=\prod_i T_i^{\alpha_i}$。定义 $A$-线性算子 $\partial^{[\alpha]}$ 为下式中 $\mathbf T^\alpha$ 的系数。
$$
 f(\mathbf X+\mathbf T)=\sum_\alpha \partial^{[\alpha]}(f)(\mathbf X)\mathbf T^\alpha .
\tag{1.2}
$$
每个 $f$ 给出有限和，$\partial^{[0]}$ 是恒等。它们称为 Hasse 偏导数。对非负多重指标 $\beta$，二项式定理给
$$
 \partial^{[\alpha]}(\mathbf X^\beta)=
 \begin{cases}
  \displaystyle\left(\prod_j\binom{\beta_j}{\alpha_j}\right)\mathbf X^{\beta-\alpha},
       & \alpha_j\le\beta_j\text{ 对所有 }j,\\
  0, & \text{其余情形}.
 \end{cases}
\tag{1.3}
$$
二项式系数通过 $\mathbb Z\to A$ 映入系数环。即使阶乘在 $A$ 中为零，系数提取仍然有意义。

**定理 1.3（乘积公式与精确阶数）。** 有
$$
 \partial^{[\alpha]}(fg)=
 \sum_{\beta+\gamma=\alpha}\partial^{[\beta]}(f)\,\partial^{[\gamma]}(g).
\tag{1.4}
$$
若 $\mathbf e_j$ 在第 $j$ 位取一、其余取零，则
$$
 [\partial^{[\alpha]},M_{X_j}]=
 \begin{cases}
  \partial^{[\alpha-\mathbf e_j]},&\alpha_j>0,\\
  0,&\alpha_j=0.
 \end{cases}
\tag{1.5}
$$
对任意 $\alpha$，$\partial^{[\alpha]}$ 的阶恰为 $|\alpha|$。

**证明。** 从 $f(\mathbf X+\mathbf T)g(\mathbf X+\mathbf T)$ 取 $\mathbf T^\alpha$ 系数即得 (1.4)。当 $g=X_j$ 时，$g(\mathbf X+\mathbf T)=X_j+T_j$，比较两项便得 (1.5)。按 $|\alpha|$ 归纳，引理 1.2 及 (1.5) 给出阶至多 $|\alpha|$。若 $|\alpha|=0$，恒等非零，结论成立。若 $|\alpha|>0$，从该算子出发，依次与各 $M_{X_j}$ 取 $\alpha_j$ 次交换子，最终得到 $\partial^{[0]}=1$。任何阶至多 $|\alpha|-1$ 的算子在同样多次交换后都落在 $\mathcal D_{-1}$，所以本算子的阶不能更低。$\square$

一变量时，$\partial^m=m!\partial^{[m]}$，可对单项式连续求导验证。因此特征 $p$ 下 $\partial^p$ 是零，而 $\partial^{[p]}(X^p)=1$。下一章将证明，这些算子不仅提供新例子，还能唯一展开全体有限阶微分算子。

## 习题

[本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 在 $\mathbb Z[X]$ 上设 $D=M_{X^2}\partial$。计算 $[D,M_X]$、$[D,M_{X^2}]$，并证明 $D$ 的阶恰为一。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 在 $\mathbb F_2[X]$ 中，依次求 $\partial^{[2]}$ 作用于 $X^2,X^3,X^4,X^5$ 的值。计算连续两次与 $M_X$ 取交换子得到的算子。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 分别在 $\mathbb Z[X,Y]$ 和 $\mathbb F_3[X,Y]$ 中计算 $\partial^{[(1,2)]}(X^3Y^4)$。在特征 $3$ 的情形另找一个单项式，使这个算子取值为 $1$，并说明它的阶。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 在 $\mathbb F_2[X]$ 上设 $D=\partial+M_X\partial^{[2]}$。计算两次与 $M_X$ 取交换子的结果，由此判断 $D$ 的精确阶。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 对任意交换 $A$-代数 $B$，证明阶至多一的 $D:B\to B$ 唯一写成 $M_{D(1)}+\delta$，其中 $\delta$ 是 $A$-导子。反过来验证每个这样的和都是阶至多一。

</div>
