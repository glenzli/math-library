# 第七十四章　点爆破究竟给 de Rham 环增加了哪些类

爆破只改变一个点附近，却可以在若干次数上增加上同调。要查清增加的是哪些类，可以把原空间和新空间各切成两块：远离该点的一块完全相同，重叠处的穿孔球也相同，只有靠近中心的一块从可缩的球变成了例外射影空间。由此不仅能数出新增的维数，还能指出哪些乘法一定为零，哪些乘到最高次会回到原来的定向类。

## 74.1　两块覆盖中的比较工具

本章都用实系数 de Rham 上同调。若 $M=U\cup V$ 是两开集覆盖，光滑形式的复形有短正合列
$$
 0\to\mathcal A^\bullet(M)\longrightarrow
   \mathcal A^\bullet(U)\oplus\mathcal A^\bullet(V)
     \xrightarrow{\ (a,b)\mapsto b|_{U\cap V}-a|_{U\cap V}\ }
        \mathcal A^\bullet(U\cap V)\to0 .
\tag{74.1}
$$
核中的两份形式能粘合；对于任一重叠形式 $c$，取从属单位分解 $\rho_U+\rho_V=1$，用 $-\rho_V c$ 与 $\rho_U c$ 分别向两开集光滑延零，差正是 $c$。故右箭头也满射。用[第五十九章](59_cech_restriction_sequence_for_projective_hypersurfaces.md)中“提升闭链再取微分”的同一个构造，得到 Mayer–Vietoris 长正合列：
$$
 \cdots\to H^{k-1}(U\cap V)\to H^k(M)
       \to H^k(U)\oplus H^k(V)\to H^k(U\cap V)\to\cdots .
\tag{74.2}
$$
这些箭头和相容的光滑拉回交换；涉及连接箭头时，可以先提升再拉回，或先拉回再用所拉回的提升，结果为同一个类。

这里会用两种简单计算。光滑形变收缩不改 de Rham 群：对同伦 $F:[0,1]\times M\to N$ 将 $F^*\alpha$ 写成 $\alpha_t+dt\wedge\beta_t$，令 $K\alpha=\int_0^1\beta_t\,dt$，展开外微分给 $F_1^*-F_0^*=dK+Kd$。故穿孔实 $m+1$ 维球和 $S^m$ 同型。对 $S^m$ 用删去两极所得的两个可缩开集，重叠收缩到 $S^{m-1}$。从 $S^0$ 的两个分量出发，(74.2) 递推得 $m\ge1$ 时 $H^0(S^m)=H^m(S^m)=\mathbb R$，其他次为零：当 $m=1$，重叠的两个分量给 $H^0$ 差映射的余核一维；当 $m>1$，重叠连通，$H^0$ 差满射，而正次数逐次由重叠升一次得到。

其次，在 $\mathbb P^m$（$m\ge1$）删掉 $[1:0:\cdots:0]$，剩余部分沿 $[Z_0:Z']\mapsto[t Z_0:Z']$（$0\le t\le1$）收缩到 $\mathbb P^{m-1}$；另取该点的小坐标球，重叠为穿孔球，收缩到 $S^{2m-1}$。由 (74.2) 得到中间次数 $0<k<2m-1$ 同于 $\mathbb P^{m-1}$（$k=1$ 时零阶差满射）；$k=2m-1$ 为零，$k=2m$ 为一维。对 $m=1$，奇数次数同样由零阶差满射和两块可缩得零。于是从 $\mathbb P^0$ 递推，只有 $0,2,\ldots,2m$ 次各一维。这些偶次可用 $1,H_m,\ldots,H_m^m$ 作基，$H_m=[\omega_{\mathrm{FS}}]$，因为其最高次积分由[第五十一章](51_canonical_bundle_and_fubini_study_form.md)归一为一，低次幂也都非零。

## 74.2　点爆破的新增项只来自例外射影空间

设 $X$ 紧致连通、复维数 $n\ge2$，$\pi:\widetilde X\to X$ 为点 $p$ 的爆破。取 $U=X\setminus\{p\}$、$V$ 为 $p$ 的小坐标球、$W=U\cap V$。爆破前后 $U,W$ 可由 $\pi$ 认作相同的开集；$V$ 可缩，而 $\widetilde V=\pi^{-1}(V)$ 沿 $(z,[u])\mapsto(tz,[u])$ 收缩到 $E=\mathbb P^{n-1}$。$W$ 收缩到 $S^{2n-1}$。

对 $1\le k\le2n-2$，(74.2) 给限制同构
$$
                 H^k(X)\simeq H^k(U),\qquad
                 H^k(\widetilde X)\simeq H^k(U)\oplus H^k(E).
\tag{74.3}
$$
对 $k>1$ 是因为两侧的 $W$ 群皆零；当 $k=1$，$H^0(V)$ 和 $H^0(\widetilde V)$ 的常数都能满射到 $H^0(W)$，所以连接箭头为零。零阶两者由相同的常数粘合条件给出。$k=2n-1$ 时，爆破前后都识别为 $H^{2n-1}(U)\to H^{2n-1}(W)$ 的核。$k=2n$ 时，则同有一个来自这条差映射的余核与 $H^{2n}(U)$ 为两端的短正合列；$\pi^*$ 两端是同一映射的恒等识别，所以中间也是同构。最后一步可直接查：中项中映成零的元素先落到左端，由左端的单射性为零；目标中的元素先提升其右端，剩余差来自左端，也能提升。故最高两次和零阶没有新增项。

令 $e=c_1(\mathcal O(E))$。在 $U$ 上这线丛有规范非零截面，故 $e|_U=0$；在 $E$ 上 $e|_E=-H_{n-1}$（见[第七十一章](71_strict_transforms_and_canonical_discrepancy.md)）。对 $1\le j\le n-1$，$e^j$ 恰好张成 (74.3) 中新增的 $2j$ 次项。拉回的正次数类限制到 $E$ 为零，因 $\pi|_E$ 常值。综上，作为分次向量空间有
$$
                H^\bullet(\widetilde X)
                    =\pi^*H^\bullet(X)\oplus
                           \bigoplus_{j=1}^{n-1}\mathbb R\,e^j .
\tag{74.4}
$$

## 74.3　乘法由两个限制和一次定向读数决定

对 $\beta\in H^{>0}(X)$，任一混合积 $e^j\pi^*\beta$（$j\ge1$）在 $U$ 与 $E$ 上都为零。在 $k\le2n-2$ 时由 (74.3) 知类本身为零；在 $k=2n-1$ 时对 $U$ 的限制单射，也为零。达到 $k=2n$ 时，[第七十三章](73_exceptional_intersections_and_blowup_volumes.md)的积分公式使这混合积积分为零，因此仍是零类：在紧致定向连通流形上，最高次调和形式为体积形式的常数倍（写作 $f\,\mathrm{vol}$，其 $d^*$ 为零充要于 $df=0$），故由第六十六章知最高次类由积分唯一决定。更高次自然为零。这同时证明
$$
                 e^n=(-1)^{n-1}\pi^*\tau_X,\qquad
                 \int_X\tau_X=1 ,
\tag{74.5}
$$
因为 (73.2) 给 $e^n$ 的积分为 $(-1)^{n-1}$，而顶次拉回保持积分。这样 (74.4) 的乘法已定：拉回之间照 $X$ 上的乘法，正次拉回与任何例外幂的混合积为零，例外幂自行相乘，到顶次用 (74.5)。

## 习题

<div data-mb-exercise="ch74-ex01">

**练习 74.1。** 用本章两开集覆盖分别写出 $\mathbb P^1$ 在次数一和二的 Mayer–Vietoris 论证。明确指出哪一个零阶差映射的满射性被用到。

</div>

<div data-mb-exercise="ch74-ex02">

**练习 74.2。** 设 $\widetilde X$ 为 $\mathbb P^3$ 在一点的爆破，$h=\pi^*H_3$。给出一组分次基并证明其实 de Rham 环可写为 $\mathbb R[h,e]/(he,e^3-h^3)$，其中 $h,e$ 的次数为二。

</div>

<div data-mb-exercise="ch74-ex03">

**练习 74.3。** 若在 $X$ 中爆破 $r$ 个互异的点，说明偶数中间次数的维数各增加多少。证明不同例外除子类的积 $e_i e_j$ 为零（作为类，不仅作为一个交数）。

</div>

<div data-mb-exercise="ch74-ex04">

**练习 74.4。** 以 $\chi_{\mathrm{dR}}(X)=\sum_k(-1)^k\dim H^k_{\mathrm{dR}}(X,\mathbb R)$ 定义 de Rham Euler 数，计算点爆破后它改变多少，并分别写出复曲面和复三维流形的数值。

</div>

<div data-mb-exercise="ch74-ex05">

**练习 74.5。** 设 $a\in H^2(X,\mathbb R)$、$\lambda\in\mathbb R$。用乘积环计算 $(\pi^*a+\lambda e)^n$ 在 $H^{2n}(\widetilde X)$ 中的表达式，并指出它为什么不要求 $a$ 是 Kähler 类。

</div>

[本章习题解答](SOLUTIONS.md#第七十四章)
