# 第二十四章　添一个因子、删一个因子，为什么会得到半自旋权

正交李代数的自然表示由对角坐标读出的权是整数，但自旋表示会出现半整数。它们并不需要先猜最高权：在外代数里添一个向量与按对偶坐标删一个向量，反复交换之后，恰好留下一个恒等算子。取这两个操作的交换子，便由占用数减去二分之一。这样既能看到半整数从哪里来，也能直接证明偶次和奇次两部分各自不可约。这里的外代数来自一个最大各向同性子空间，而不是自然正交表示本身的外代数。

## 24.1　把正交配对写成反交换关系

全章在 $\mathbb C$ 上。令 $U$ 是 $n$ 维空间，取基 $u_1,\ldots,u_n$ 及对偶基 $\xi_1,\ldots,\xi_n$。设 $V=U\oplus U^*$，取非退化对称双线性形式
$$
b(u+\xi,v+\eta)=\xi(v)+\eta(u).
$$
记 $S=\bigwedge U$。令 $\varepsilon(u)$ 为左楔乘 $u$，$\iota(\xi)$ 为按 $\xi$ 缩并；缩并逐项删去第 $j$ 个因子，并乘 $(-1)^{j-1}$ 与该因子的 $\xi$ 值。

**引理 24.1（Clifford 关系）。** 记 $\gamma(u+\xi)=\varepsilon(u)+\iota(\xi)$，则
$$
\gamma(v)\gamma(w)+\gamma(w)\gamma(v)=b(v,w)I_S .
\tag{24.1}
$$

**证明。** 左楔乘的反交换性来自外积，两个缩并的反交换性来自成对删去两个位置时的相反符号。由缩并规则，
$$
\iota(\xi)(u\wedge s)=\xi(u)s-u\wedge\iota(\xi)s .
$$
故混合反交换子为 $\xi(u)I_S$。将两种纯项与两种混合项合并即得式 (24.1)。$\square$

这里特意使用 $b(v,w)$ 而不是 $2b(v,w)$ 作为反交换子的右边，因此 $\gamma(v)^2=b(v,v)I_S/2$；这个因子在下一章的张量分裂中也要保留。

## 24.2　二次算子给出李代数表示

正交李代数 $\mathfrak{so}(V,b)$ 由满足 $b(Tx,y)+b(x,Ty)=0$ 的线性算子组成。定义
$$
T_{v,w}x=b(w,x)v-b(v,x)w .
$$
从 $\bigwedge^2 V$ 到 $\mathfrak{so}(V,b)$ 的映射 $v\wedge w\mapsto T_{v,w}$ 是同构：借 $b$ 把自同态转成双线性形式，斜对称自同态恰对应交替形式，而 $b$ 给 $V$ 与 $V^*$ 的同构将这些楔积送到交替形式的生成元，因而给出逆向识别。

**定理 24.2（自旋作用）。** 公式
$$
\rho(T_{v,w})=\tfrac12[\gamma(v),\gamma(w)]
              =\gamma(v)\gamma(w)-\tfrac12 b(v,w)I_S
\tag{24.2}
$$
定义李代数表示。并且 $\gamma:V\to\operatorname{End}(S)$ 关于 $\mathfrak{so}(V,b)$ 的自然作用与端同态上的交换子作用等变。

**证明。** 右式是交替双线性的，故给整个李代数上的线性映射。用式 (24.1) 把最后一个 Clifford 因子穿过两个因子，得到
$$
[\rho(T_{v,w}),\gamma(x)]
=b(w,x)\gamma(v)-b(v,x)\gamma(w)=\gamma(T_{v,w}x).
\tag{24.3}
$$
对任意 $T\in\mathfrak{so}(V,b)$，由斜对称性直接展开有
$$
[T,T_{v,w}]=T_{Tv,w}+T_{v,Tw}.
$$
另一方面，$[\rho(T),-]$ 对算子乘积满足 Leibniz 规则，因此由 (24.3) 作用在 (24.2) 上，得到 $\rho(T_{Tv,w})+\rho(T_{v,Tw})$。两式相合，故 $\rho$ 确实保持李括号，不只是保持它在生成 Clifford 算子上的效果。$\square$

## 24.3　奇偶分量、权和最高向量

记 $H_i=T_{u_i,\xi_i}$。它在 $u_i$ 上取正特征值 $1$，在 $\xi_i$ 上取 $-1$，在其他基向量上取零。令 $e_i$ 表示定义在这些 $H_j$ 上的权坐标，由 $e_i(H_j)=\delta_{ij}$ 定义。对 $J\subseteq\{1,\ldots,n\}$，用 $s_J$ 表示其递增指标外积，$s_{\varnothing}=1$。由式 (24.2)，
$$
\rho(H_i)=\varepsilon(u_i)\iota(\xi_i)-\tfrac12 I_S,\qquad
\operatorname{wt}(s_J)=\sum_i(\mathbf1_{i\in J}-\tfrac12)e_i .
\tag{24.4}
$$
这是因为先缩并再楔回，在占用 $i$ 时两次符号相抵，恰给 $s_J$，未占用则给零。

**定理 24.3（两份半自旋模）。** 对 $n\ge2$，$S^{\rm even}$ 与 $S^{\rm odd}$ 是 $\mathfrak{so}_{2n}(\mathbb C)$ 的两个不等价不可约表示，各有维数 $2^{n-1}$。式 (24.4) 给出全部权，每个在其所在分量中重数为一。

**证明。** 二次算子保持次数的奇偶性。各个 $s_J$ 的权不同；任一不为零的子模都含某个 $s_J$，因为可用诸 $\rho(H_i)$ 的多项式作逐个占用数投影，抽出非零坐标。不同指标 $i,j$ 的两个纯楔乘、两个纯缩并与混合操作 $\varepsilon(u_i)\iota(\xi_j)$ 都在式 (24.2) 的像中，分别能在条件满足时成对添因子、成对删因子或把 $j$ 换成 $i$，结果为非零的基向量倍数。偶数大小的指标集可先删到空集，再加到任一偶数大小的指标集；奇数大小则删到单元素集，先换成目标中的一个指标，再成对加其余指标。于是每个分量都不可约。两份分量的权集不交，所以不等价；翻转任意一个固定指标的占用与否给出偶、奇指标集间的双射，得到维数。$\square$

若采用正根 $e_i-e_j$ 与 $e_i+e_j$（$i<j$），相应提升操作分别为 $\varepsilon(u_i)\iota(\xi_j)$ 与 $\varepsilon(u_i)\varepsilon(u_j)$。它们消去 $s_{\{1,\ldots,n\}}$，也消去 $s_{\{1,\ldots,n-1\}}$：前者已占满，后者只空最后一个指标，既不能再添加一对，也不能用较小的空指标接替较大的占用指标。因此两条最高权分别为
$$
\tfrac12(e_1+\cdots+e_n),\qquad
\tfrac12(e_1+\cdots+e_{n-1}-e_n);
$$
哪一条属于偶次取决于 $n$ 的奇偶。本章只构造李代数表示，不把这两份表示当成特殊正交群本身的表示。另参看 [Pavel Etingof，Lie Groups and Lie Algebras，第 32 讲](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=170)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十四章)

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 当 $n\ge3$ 时，用 $u_2\wedge u_3$ 核算 $\iota(\xi_2)\varepsilon(u_1)$ 与 $\varepsilon(u_1)\iota(\xi_2)$ 的相消；再用 $u_1\wedge u_2\wedge u_3$ 核算 $\varepsilon(u_2)\iota(\xi_2)$ 的符号。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 求 $[T_{u_1,u_2},T_{\xi_2,\xi_1}]$。在 $n=2$ 时直接用两个复合算子在全部外积基上的作用检验括号。

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 对 $n=3$ 列出两个半自旋模各自的全部权，以 $(e_1,e_2,e_3)$ 坐标写成符号三元组。指出最高权各在哪个分量。

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** 设 $A:U\to U$，令 $\widetilde A(u+\xi)=Au-\xi\circ A$。证明 $\rho(\widetilde A)$ 等于 $A$ 的外代数推导作用减去 $\tfrac12\operatorname{tr}A$ 倍恒等；算出 $A=I_U$ 在第 $j$ 次外幂的特征值。

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 用形式变量 $x_i^{1/2}$ 写出两个半自旋特征标的和与差的乘积式，再由它们恢复两个分量的维数。

</div>
