# 第四十章　Seifert 形式有半维相消空间时，多项式为何必须裂成互反因子

一个整系数双线性型可能在半数维度上完全为零，而这半数维度自己仍有很多非零向量。对于 Seifert 矩阵，这样的相消空间迫使 Alexander 多项式具有特殊的因式分解，并在上一章的分式链接配对中产生自正交子模。本章把这些条件用同一组分块矩阵推导出来，并说明即使多项式通过检验，仍可能被签名排除。

## 40.1 半维消失条件及其整系数含义

设 $V$ 为 $2g$ 阶整系数 Seifert 矩阵。若存在秩 $g$ 的整直和因子 $L\subset\mathbb Z^{2g}$，且双线性型 $v(x,y)=x^{\mathsf T}Vy$ 在 $L\times L$ 上恒为零，则称这个矩阵为代谢型（metabolic）。要求 $L$ 是整直和因子很重要：它允许取 $L$ 的整基并扩充到整个基，因此可用整可逆合同把 $V$ 写成

$$
V=\begin{pmatrix}0&P\\Q&S\end{pmatrix},
\quad P,Q,S\in M_g(\mathbb Z).
\tag{40.1}
$$

只要求对角读数 $v(x,x)=0$ 并不自动给双线性型恒为零，我们明确要求所有 $x,y\in L$ 的配对都为零。若一个结的 Seifert 矩阵可经 $S$-等价变为代谢型，则该结称为代数 slice。我们讨论的下列障碍都是代数层面的；把它们用于光滑四维圆盘的 slice 结还需要相应的几何定理，不能在不证明该桥梁时将代数条件当成几何充分条件。

因为 $V-V^{\mathsf T}$ 是整可逆的交形式，(40.1) 强制 $P-Q^{\mathsf T}$ 整可逆。事实上，将 $V-V^{\mathsf T}$ 的前后两组 $g$ 列交换，就得到对角块 $P-Q^{\mathsf T}$ 和 $Q-P^{\mathsf T}=-(P-Q^{\mathsf T})^{\mathsf T}$ 的分块三角矩阵，由此其行列式等于 $\det(P-Q^{\mathsf T})^2=1$。

## 40.2 互反因式分解与行列式的平方条件

仍取 $M=V-tV^{\mathsf T}$（[第 8 章](08_infinite_cyclic_cover_and_alexander_polynomial.md)的约定），现在写为

$$
M=\begin{pmatrix}0&F\\G&C\end{pmatrix},\qquad
F=P-tQ^{\mathsf T},\quad
G=Q-tP^{\mathsf T}=-t\bar F^{\mathsf T},\quad
C=S-tS^{\mathsf T}.
\tag{40.2}
$$

由交换前后两组 $g$ 列可计算

$$
\det M=(-1)^g\det F\det G
=t^g\det F\ \overline{\det F}.
$$

注意 $\det F(1)=\pm1$。令 $f=\det F\in\mathbb Z[t]$，则对称归一化的 Alexander 多项式满足

$$
\boxed{\Delta_K(t)=f(t)f(t^{-1}),\qquad f(1)=\pm1.}
\tag{40.3}
$$

因为 Alexander 多项式不受 $S$-等价影响，(40.3) 对只需经 $S$-等价才出现代谢型矩阵的结也为必要条件。特别地，在 $t=-1$ 处得到 $\Delta_K(-1)=f(-1)^2$，它必须是非负奇整数的平方（由 $\Delta_K(1)=1$，$\Delta_K(-1)$ 模二为一）。

这个要求不是仅在复数域上把互反零点两两分组。它要求因子 $f$ 有整系数，因此有时只用整数除法就能排除。

例如若 $\Delta(t)=a(t+t^{-1})+1-2a$ 且 $a\ne0$，其跨度为二。如果 (40.3) 成立，$f$ 的跨度必为一，因为最大、最小项在乘积首尾绝不能消掉。去掉无关的单项式单位后可取 $f(t)=p-qt$，其中 $p,q\in\mathbb Z$、$p-q=\pm1$。所以 $a=-pq$，只能是 $-n(n+1)$ 的形式，$n$ 为非负整数。比如 $\Delta=3-t-t^{-1}$ 中 $a=-1$，在负一处为五，已经不满足平方条件，因而排除代数 slice。通过这一检验仍不保证存在代谢型矩阵。

## 40.3 分式链接配对中的一个自正交子模

固定一份 (40.1) 的矩阵，沿用[上一章的配对](39_seifert_blanchfield_pairing_and_s_equivalence.md)。由 $F(1)$、$G(1)$ 整可逆，$F,G$ 在 $Q=\mathbb Q(t)$ 中可逆，且乘 $t-1$ 在它们各自的余核中可逆（证明同上一章，行列式在一处取 $\pm1$）。对 (40.2) 直接分块求逆：

$$
M^{-1}=
\begin{pmatrix}
-G^{-1}CF^{-1}&G^{-1}\\ F^{-1}&0
\end{pmatrix}.
\tag{40.4}
$$

设 $\mathcal P\subset A=\operatorname{coker}M$ 是所有最后 $g$ 个生成元张成的像，即由 $[(0,y)^{\mathsf T}]$ 组成。若某一这类向量本身为关系，则 $M(x,z)^{\mathsf T}=(0,y)^{\mathsf T}$，第一块行给 $Fz=0$ 从而 $z=0$，第二块给 $y=Gx$，反之显然。所以有短正合列

$$
0\longrightarrow
\operatorname{coker}G\ \xrightarrow{\;[y]\mapsto[(0,y)]\;}
A\ \xrightarrow{\;[(x,y)]\mapsto[x]\;}
\operatorname{coker}F\longrightarrow0.
\tag{40.5}
$$

右端映射良定义，因为关系的第一块正是 $Fz$；若 $x$ 在 $F$ 的像中，可减去相应后半关系列，使代表的第一块为零，故它的核恰为左端像 $\mathcal P$。

由 (40.4) 的右下零块，$\mathcal B(\mathcal P,\mathcal P)=0$。更强地，$\mathcal P$ 的正交补就是自己。若对象 $[(x,y)]$ 与每个 $[(0,z)]$ 正交，则对所有 $z\in\Lambda^g$ 有

$$
(t-1)z^* F^{-1}x\in\Lambda.
$$

逐一取标准列得 $(t-1)F^{-1}x\in\Lambda^g$，所以 $(t-1)[x]=0$ 于 $\operatorname{coker}F$。该算子可逆，故 $[x]=0$。从 (40.5) 得 $[(x,y)]\in\mathcal P$。反过来已由右下零块证明。因此

$$
\boxed{\mathcal P=\mathcal P^\perp.}
\tag{40.6}
$$

这是分式链接配对的代谢型结构，意味着存在一个恰是自身正交补的子模，而不只是核中偶然找到一些两两零读数的类。它不要求短正合列 (40.5) 自然分裂。

## 40.4 签名给出独立于范数分解的障碍

令 $\omega\in\mathbb C$ 满足 $|\omega|=1$、$\omega\ne1$，考虑[第 10 章](10_levine_tristram_signatures_and_jumps.md)的 Hermitian 型

$$
H_\omega=(1-\omega)V+(1-\bar\omega)V^{\mathsf T}.
$$

它等于 $(1-\omega)M(\omega^{-1})$，故在 $\Delta_K(\omega)\ne0$ 时非退化。若 $V$ 为代谢型，其半维整直和因子复化为 $g$ 维全零子空间。设非退化 Hermitian 型惯性指标为 $(p,q)$、$p+q=2g$。一个全零子空间投到正特征子空间必须单射：非零向量若只有负分量，就会有严格负值。投到负特征子空间也同理。于是 $g\le p,q$，迫使 $p=q=g$，签名为零。

由第 10 章的 $S$-等价不变性，只要结代数 slice，这些非根处的签名必为零。特别地，$-1$ 总不是 Alexander 多项式的根，经典签名必须为零。

对第 9 章中的三叶结 $T$，$\Delta_T=t+t^{-1}-1$、$\sigma(T)=-2$。连通和 $T\#T$ 的多项式恰是 $\Delta_T^2$，因 $\Delta_T$ 自身对称，可以写成 (40.3) 的范数（把 Laurent 因子乘一个 $t$ 即成为整多项式）。然而经典签名为 $-4$，所以它不可能代数 slice。相比之下，矩阵 $V\oplus(-V)$ 总有整直和因子 $\{(x,x)\}$，秩等于总秩的一半且其整个双线性型恒零，确为代谢型。

由此可见，多项式范数、签名和分式链接子模是相关而不等价的层次。前两个容易计算，是代谢型的必要检验；保存完整的代谢型子模则提供更精细的结构信息。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 对 $V=\begin{pmatrix}0&p\\q&r\end{pmatrix}$，假设 $p-q=\pm1$。说明它是代谢型，直接求 $\Delta(t)$ 及 $\Delta(-1)$。哪几种 $r$ 会影响所求多项式？

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 对 $V=\begin{pmatrix}0&2\\1&3\end{pmatrix}$，写出 (40.5) 两端的循环模，计算 $M^{-1}$ 的下右条目及下左条目，并验证子模的自身正交补性质。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 证明任意 $n$ 阶整数矩阵 $V$ 的 $V\oplus(-V)$ 中，对角子群是整直和因子且双线性型在它上恒零。对第 9 章给出的三叶结矩阵，用交换两列和对应两行证明 $V_T^{\mathsf T}$ 与 $V_T$ 整合同，借此说明 $T\#T^{\rm mir}$ 的矩阵是代谢型，而 $T\#T$ 不是。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 假设一个 $2g$ 阶代谢型 Seifert 矩阵的 $H_\omega$ 可能退化，惯性指标记为 $p,q,z$。利用半维全零子空间证明 $\lvert p-q\rvert\le z$。为何当 $\Delta_K(\omega)\ne0$ 时此式重新给签名零？

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 对 $\Delta=a(t+t^{-1})+1-2a$、$a\in\mathbb Z$，证明它能写成整系数 Laurent 范数与 $\Delta(-1)$ 是非负整数平方在这个特定族中互相等价。分别检验 $a=-2,-3,-6,1$。强调这里的结论只关于多项式，不是关于结的代谢型或 slice 充分条件。

</div>

[查看本章题解](SOLUTIONS.md#第四十章)
