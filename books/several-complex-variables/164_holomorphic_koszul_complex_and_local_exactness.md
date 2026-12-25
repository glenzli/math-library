# 第一百六十四章　全纯函数列的 Koszul 复形与局部正合

设若干全纯函数定义了同一个公共零集。如果想理解这些方程之间的关系，仅仅知道零点在哪里还不够：例如 $z^2,zw$ 的公共零集与单个方程 $z=0$ 相同，而前者额外携带了零集上的某种代数信息。Koszul 复形把方程、它们的关系以及关系之间的更高阶关系统一写进外代数。先在局部环中研究其正合性，之后才能区分局部可解、全局可解以及公共零集本身造成的障碍。

## 164.1　收缩微分

令 $R$ 为含单位的交换环，$f_1,\ldots,f_m\in R$，$E=R^m$ 有标准基 $e_1,\ldots,e_m$。定义 $K_k=\bigwedge^k_R E$（$0\le k\le m$，其他次数为零，$K_0=R$），以及降低外次数的 $R$ 线性算子

$$
 \delta(e_{i_1}\wedge\cdots\wedge e_{i_k})
   =\sum_{a=1}^k(-1)^{a-1}f_{i_a}
        e_{i_1}\wedge\cdots\wedge\widehat{e_{i_a}}
                              \wedge\cdots\wedge e_{i_k}.
\tag{164.1}
$$

帽号表示略去相应项。特别地，$\delta e_j=f_j$，$\delta$ 在 $K_0$ 上为零。这是由协向量 $(f_1,\ldots,f_m)$ 诱导的收缩，不是对变量作偏导。

对齐次外次数为 $k$ 的 $\xi$，在楔积基上检查省略某个因子的两种位置可得

$$
 \delta(\xi\wedge\eta)=\delta\xi\wedge\eta
                               +(-1)^k\xi\wedge\delta\eta .
\tag{164.2}
$$

并且连续略去两个不同位置时，按相反顺序略去产生同一剩余项、系数 $f_if_j=f_jf_i$ 相等但符号相反，故 $\delta^2=0$。于是得到称为 Koszul 复形的链复形

$$
 0\longrightarrow K_m\xrightarrow{\delta}\cdots
   \xrightarrow{\delta}K_1\xrightarrow{\delta}K_0\longrightarrow0.
\tag{164.3}
$$

其第 $k$ 个同调群 $H_k=\ker(\delta:K_k\to K_{k-1})/\operatorname{im}(\delta:K_{k+1}\to K_k)$ 描述无法由下一层关系生成的循环。特别地

$$
 H_0=R/(f_1,\ldots,f_m).
\tag{164.4}
$$

这里的商环保留乘法结构。例如取全纯芽环，商环可能不整约，这比单纯的点集零集更细。

## 164.2　一个单位足以产生收缩同伦

设存在 $b=\sum b_je_j\in K_1$ 使 $\delta b=\sum f_jb_j=1$。令 $S\xi=b\wedge\xi$，由 (164.2) 得

$$
                 \delta S+S\delta=I.
\tag{164.5}
$$

因此任意循环 $\delta\xi=0$ 都有 $\xi=\delta(S\xi)$，所有次数同调均为零。这不要求 $R$ 为域或者整环，只要求这样的 $b$ 存在。

对复域 $D$ 中一组全纯函数 $f_j$，假设它们没有公共零点。对任意点 $x$，必有某个 $f_j(x)\ne0$，故 $f_j$ 在足够小邻域内是全纯单位，取 $b=f_j^{-1}e_j$ 即可。因此在每个点的全纯芽环中 Koszul 复形完全正合；相应的复形作为全纯函数层的复形也是正合的（层正合按芽判断）。然而这一步尚未证明能够在全域上选出同一个全纯 $b$。例如两个函数分别在不同区域无零时，局部倒数可能无法直接贴合。下一章用 $\bar\partial$ 解决这个问题。

## 164.3　有公共零集时的正则序列

回到交换环 $R$。称 $f_1,\ldots,f_m$ 为正则序列，如果总理想 $(f_1,\ldots,f_m)$ 为真理想，且每个 $f_j$ 在商环 $R/(f_1,\ldots,f_{j-1})$ 中的像是非零因子（即乘以它的映射单射）。当 $j=1$ 时商环就是 $R$。由于各中间理想均包含于最后的真理想，所以商环都不是零环。

**定理 164.1。** 若 $f_1,\ldots,f_m$ 为正则序列，则其 Koszul 复形的 $H_k=0$ 对所有 $k>0$ 成立。添加自然商映射 $K_0\to R/(f_1,\ldots,f_m)$ 后得到自由模正合列。

**证明。** 当 $m=1$，正次数复形仅为 $R\xrightarrow{f_1}R$，而 $f_1$ 为非零因子，所以 $H_1=0$。设对 $m-1$ 成立，记前 $m-1$ 个元素的复形和微分为 $K'$、$\delta'$。任取 $K_k$ 中的循环 $\xi$、$k>0$，唯一写成

$$
 \xi=a+e_m\wedge b,\qquad a\in K'_k,\quad b\in K'_{k-1}.
$$

由 (164.2)，

$$
 \delta'b=0,\qquad
 \delta'a+f_m b=0 .
\tag{164.6}
$$

先设 $k\ge2$，则 $b$ 为正次数循环，由归纳假设有 $c\in K'_k$ 使 $b=\delta'c$。若 $k=1$，则 $b\in R$，第二式说明 $f_m b$ 在理想 $(f_1,\ldots,f_{m-1})$ 中。由 $f_m$ 在对应商环中为非零因子可知 $b$ 也属于这个理想，故同样存在 $c\in K'_1$ 使 $b=\delta'c$。

因为 $\delta(-e_m\wedge c)=-f_mc+e_m\wedge b$，故

$$
 \xi-\delta(-e_m\wedge c)=a+f_mc\in K'_k.
$$

它仍是循环，也可直接由 (164.6) 看出 $\delta'(a+f_mc)=0$。由于 $k>0$，再用归纳假设有 $d\in K'_{k+1}$ 使 $a+f_mc=\delta'd$。于是 $\xi=\delta(d-e_m\wedge c)$，所有正次数循环均为边界。$H_0$ 就是 (164.4)，所以加上商映射后全复形正合，每一 $K_k$ 都是有限秩自由模。证毕。

此证明指出正则序列条件的关键位置：在 $k=1$ 时，必须能由 $f_m b$ 落入旧理想推出 $b$ 落入旧理想。如果新方程在旧商环中成了零因子，这个推理就可能失败，不能直接断言复形正合。

## 164.4　坐标方程与非正则例子

在原点的全纯芽环 $R=\mathbb C\{z_1,\ldots,z_n\}$，若 $m\le n$，坐标序列 $z_1,\ldots,z_m$ 是正则序列。事实上，对任一 $j$，商 $R/(z_1,\ldots,z_{j-1})$ 同构于 $\mathbb C\{z_j,\ldots,z_n\}$：把前 $j-1$ 个变量设成零给满射，核就是它们生成的理想，逐个将 Taylor 级数中含相应变量的项除以该变量即可验证（所得局部级数仍收敛）。该商是整环，$z_j$ 非零，因此为非零因子。定理 164.1 给出对应坐标线性子空间结构环的 Koszul 自由分解。

反观 $R=\mathbb C\{z,w\}$、$f_1=z^2,\ f_2=zw$。$f_1\ne0$，但 $zw$ 在 $R/(z^2)$ 中是零因子，因为它乘 $z$ 落入 $(z^2)$ 而 $z$ 不在该理想中。于是正则性失败。现在不仅检查条件失败，还实际计算一阶同调。令 $\xi=ae_1+be_2$，则

$$
 \delta\xi=z^2a+zwb=z(za+wb).
$$

由于 $R$ 是整环，循环条件为 $za+wb=0$。令 $w=0$ 得 $za(z,0)=0$，故 $a(z,0)=0$，从而 $a=wh$ 对某芽 $h$；代入并约去 $w$ 得 $b=-zh$。所以一阶循环模由 $we_1-ze_2$ 自由生成。另一方面

$$
 \delta(e_1\wedge e_2)=z^2e_2-zwe_1=-z(we_1-ze_2),
$$

故 $H_1\cong R/(z)$ 非零。最高次数 $H_2=0$，因为 $\delta(ce_1\wedge e_2)=0$ 强制 $cz^2=0$，所以 $c=0$。这一非零同调确实观测到了公共零集沿 $z=0$ 方向上的代数结构，而该结构不能从零点集合的几何位置单独读出。

## 习题

<div data-mb-exercise="ch164-ex01">

**练习 164.1。** 三个生成元时，写出 $\delta(e_1\wedge e_2\wedge e_3)$，逐项核对 $\delta^2(e_1\wedge e_2\wedge e_3)=0$。

</div>

<div data-mb-exercise="ch164-ex02">

**练习 164.2。** 在 $R=\mathbb C[z]$ 取 $f_1=z,f_2=1-z$。给出具体的收缩同伦 $S$，并说明所有 Koszul 同调都为零。

</div>

<div data-mb-exercise="ch164-ex03">

**练习 164.3。** 在全纯芽环 $R=\mathbb C\{z,w\}$ 取 $f_1=z,f_2=w$，不直接引用正则序列定理，计算 $H_0,H_1,H_2$。

</div>

<div data-mb-exercise="ch164-ex04">

**练习 164.4。** 在 $R=\mathbb C\{z,w\}$ 取 $f_1=z,f_2=z$，计算一阶、二阶同调，并比较与仅用一个方程 $z$ 的复形。

</div>

<div data-mb-exercise="ch164-ex05">

**练习 164.5。** 在 $\mathbb C\{z,w\}$ 中，计算非正则序列 $z^2,zw$ 的 $H_1$，列出一个不能写成 Koszul 边界的循环，并证明其非边界性。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十四章)
