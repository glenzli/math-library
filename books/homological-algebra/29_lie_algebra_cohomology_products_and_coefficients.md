# 第二十九章　李括号如何改变上同调的乘积和系数

上一章的自由分解把括号写成了边界修正。现在对它取线性对偶：一个线性形式若能读到某个括号，便产生一个二次边界。于是两个非零的一次类的乘积可能恰是边界，但三次类仍能由别的方向构成。用三维 Heisenberg 李代数把这个现象走一遍后，再看二维非阿贝尔李代数：只改变系数的作用，零次、一次和二次的上同调都可能移动。这里的乘法也要和 Ext 的复合核对，而不只在外代数里记一个形式规则。

## 29.1　从自由链读出上链公式

沿用[第二十八章](28_chevalley_eilenberg_resolution_and_pbw_filtration.md)的 $\mathfrak g,A$。对任意左 $\mathfrak g$-模 $M$，亦即左 $A$-模，定义
$$
C^q(\mathfrak g,M)=\operatorname{Hom}_k(\bigwedge^q\mathfrak g,M),
\qquad H^q(\mathfrak g,M)=H^q(C^\bullet(\mathfrak g,M)).
$$
这里 $C^\bullet$ 是 $\operatorname{Hom}_A(K_\bullet,M)$ 的具体形式。对任意 $\omega\in C^q$，微分为
$$
(d\omega)(x_1,\ldots,x_{q+1})
=\sum_i(-1)^{i+1}x_i\omega(x_1,\ldots,\widehat{x_i},\ldots,x_{q+1})
+\sum_{i<j}(-1)^{i+j}
 \omega([x_i,x_j],x_1,\ldots,\widehat{x_i},\ldots,\widehat{x_j},\ldots,x_{q+1}) .
\tag{29.1}
$$
因此 $H^q(\mathfrak g,M)=\operatorname{Ext}^q_A(k,M)$。在零次，$dm$ 取值 $x\mapsto xm$；在一次，闭链条件是
$$
\omega([x,y])=x\omega(y)-y\omega(x).
$$
这些只是由自由分解读出的公式，不需要假定李代数已积分成某个李群。历史来源见 [Chevalley 与 Eilenberg 的原始论文，第 1 节](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/chev-eilen.pdf#page=3)。

## 29.2　为什么楔积就是自扩张乘积

**命题 29.1。** 平凡系数时，$C^q(\mathfrak g,k)=\bigwedge^q\mathfrak g^*$；其微分对楔积满足带符号 Leibniz 规则，且由 $(d\lambda)(x,y)=-\lambda([x,y])$ 决定。上同调上的楔积对应 $\operatorname{Ext}^\bullet_A(k,k)$ 的 Yoneda 乘积，约定是先用右因子作提升，再用左因子评价。

**证明。** 在上一章的正规化左 bar 分解上，一个平凡系数 $q$-上链 $\beta$ 是 $A_+^{\otimes q}\to k$ 的多线性函数，左首槽经 $\epsilon$ 取值。设 $\beta$ 为闭链。一个链层提升在次数 $n$ 的公式是
$$
B_{n+q}\longrightarrow B_n,\qquad
 a|a_1|\cdots|a_{n+q}\longmapsto
 (a|a_1|\cdots|a_n)\,\beta(a_{n+1},\ldots,a_{n+q}) .
$$
余下的前缀合并在微分两边相同；从第 $n$ 槽开始的合并项按 $(-1)^{n-1}$ 的公因子合成 $d\beta(a_n,\ldots,a_{n+q})=0$。零次的增广验证它确实提升 $\beta$。因此按[第二十一章](21_yoneda_products_for_truncated_polynomial_modules.md)的链层复合，$\alpha$ 与 $\beta$ 的乘积由先在前段评价 $\alpha$、再在后段评价 $\beta$ 的上链表示；次数零的乘积是标量乘法。这个上链乘法也满足 Leibniz 法则：展开微分，前段内部与前后交界的合并由 $d\alpha$ 给出，剩余项由 $d\beta$ 带前段次数的符号给出。

对这个乘积预复合 $\operatorname{Alt}$：每一排列唯一分成选择前段位置的洗牌，以及前、后段各一个内部排列。符号相乘，结果恰是两份预复合上链的楔积。由于 $\operatorname{Alt}$ 是逐次单射，任一平凡系数外积上链都可从 bar 上链限制而来，因而 Leibniz 规则也传下来。度一的公式已由 (29.1) 给出，外代数又由度一生成，遂唯一确定微分。最后，$\operatorname{Alt}$ 在增广处提升恒等且两侧都为投射分解，依[第四章](04_projective_and_injective_resolutions.md)的提升唯一性，诱导同一个 $\operatorname{Ext}$ 上的同构；它保持上面已核对的乘法。$\square$

## 29.3　括号与系数分别怎样改变答案

**例 29.2（Heisenberg 李代数）。** 令 $\mathfrak n$ 的基为 $x,y,z$，唯一非零基本括号为 $[x,y]=z$，取对偶基 $a,b,c$。有 $da=db=0,\ dc=-a\wedge b$。所有二次形式都闭，因为 $da,db$ 为零，而 $d(a\wedge c),d(b\wedge c)$ 的非零候选项都重复一个因子。故
$$
H^0=k,\quad
H^1=\langle[a],[b]\rangle,\quad
H^2=\langle[a\wedge c],[b\wedge c]\rangle,\quad
H^3=\langle[a\wedge b\wedge c]\rangle .
$$
一次类的乘积 $[a][b]$ 是零，因为 $a\wedge b$ 是边界；但
$$
[a]\,[b\wedge c]=[a\wedge b\wedge c],\qquad
[b]\,[a\wedge c]=-[a\wedge b\wedge c].
$$
后面的三次类非零来自二次微分全部为零，不是只凭次数猜的。

**例 29.3（二维仿射李代数的扭系数）。** 令 $\mathfrak r$ 的基为 $x,y$，且 $[x,y]=y$。每个一维模 $k_\lambda$ 都可写成 $x$ 乘 $\lambda$、$y$ 乘零，因为一维算子的交换子为零。对偶基仍记 $a,b$。由 (29.1)，
$$
 d^0(1)=\lambda a,\qquad
 d^1(r a+s b)=(\lambda-1)s\,a\wedge b .
$$
因此 $\lambda=0$ 时各次维数为 $(1,1,0)$，$\lambda=1$ 时为 $(0,1,1)$，其余为 $(0,0,0)$。两种临界值不同：一个来自系数作用的零次不变性，另一个来自作用项和括号项在一次的相消。

## 习题

[查看本章题解](SOLUTIONS.md#第二十九章)

<div data-mb-exercise="ch29-ex01">

**练习 29.1。** 计算 $\mathfrak{sl}_2(k)$ 的平凡系数上同调全体维数。可取 $[h,e]=2e,\ [h,f]=-2f,\ [e,f]=h$。

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2。** 设 $\mathfrak g$ 阿贝尔，一维模由非零线性形式 $\lambda$ 给出。证明其所有次数的上同调都为零，并指出为何改成 $\lambda=0$ 时结论完全不同。

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3。** 解释例 29.2 的上同调代数为什么不能只由一次类生成。计算用楔积给出的 $H^1$ 与 $H^2$ 到 $H^3$ 的配对矩阵。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4。** 对例 29.2 的 $\mathfrak n$，令 $x$ 在一维模上乘非零 $\lambda$、$y,z$ 作用为零。逐次写出微分并计算全部上同调。

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5。** 对同一 $\mathfrak n$，取基 $m_0,m_1$ 的二维模 $M$，使 $xm_1=m_0,\ xm_0=0$ 且 $y,z$ 作用为零。由 $0\to k m_0\to M\to k\overline m_1\to0$ 的上同调长正合列，计算从一次到二次以及从二次到三次的两个连接映射。

</div>
