# 第九十一章　圈停车代数的 Koszul Betti 数与块树乘法

上一章证明，图沿割点粘合之后，停车商代数拆成不同变量集上商环的张量积。对于由边和圈反复粘合得到的图，单纯 Hilbert 多项式的乘法只描述了单项式基数；如果进一步希望知道自由分辨每一阶的最小生成元数，还需要分析张量积如何影响 Betti 数。我们先在圈图上直接计算 Koszul 同调，由此获得全部 Betti 数，再利用割点分解求出一大类图的自由分辨秩。

## 91.1 圈图的平方零代数

设 $G=C_N$ 为长度 $N\ge3$ 的简单圈，固定一个根，记 $n=N-1$ 个非根顶点的变量为 $x_1,\ldots,x_n$，取任意域 $\mathbb k$。令
$$
 R=\mathbb k[x_1,\ldots,x_n],\qquad
 \mathfrak m=(x_1,\ldots,x_n).
$$
上一章证明其停车单项式理想为 $\mathfrak m^2$，故圈停车代数是
$$
 B_n=R/\mathfrak m^2\cong\mathbb k\oplus U,
 \qquad U=\operatorname{span}_{\mathbb k}\{\overline{x_1},\ldots,\overline{x_n}\},
 \qquad U^2=0.
 \tag{91.1}
$$
其中 $U$ 的元素均为总次数一。该代数的 Hilbert 多项式为 $1+nt$，底座为 $U$。我们要计算其总 Betti 数与总次数分次 Betti 数，即
$$
 \beta_{k,j}=\dim_{\mathbb k}
       \operatorname{Tor}_k^R(B_n,\mathbb k)_j,
 \qquad \beta_k=\sum_j\beta_{k,j}.
$$
这里底域作为 $R$ 模由 $R\to R/\mathfrak m=\mathbb k$ 给出。

## 91.2 Koszul 复形与多次数收缩

令 $V$ 为 $n$ 维向量空间，基为 $e_1,\ldots,e_n$。给 $e_i$ 与变量 $x_i$ 相同的多次数，并考虑多次数分次自由 $R$ 模
$$
 K_k=R\otimes_{\mathbb k}\bigwedge^k V,
 \qquad 0\le k\le n.
$$
定义边界
$$
 d(f\otimes e_{i_1}\wedge\cdots\wedge e_{i_k})
 =\sum_{a=1}^k(-1)^{a-1}x_{i_a}f\otimes
       e_{i_1}\wedge\cdots\widehat e_{i_a}\cdots\wedge e_{i_k}.
 \tag{91.2}
$$
其中 $i_1<\cdots<i_k$；令 $K_0=R$ 并增广到 $\mathbb k$。两次删去不同外积因子时，各项乘相同的两个变量且符号相反，因此 $d^2=0$。$d_1$ 的像是变量生成的极大理想，恰为增广映射的核。

**命题。** 这个增广复形是 $\mathbb k$ 的自由 $R$ 分辨。

**证明。** 固定多次数 $a\in\mathbb Z_{\ge0}^n$，令 $P=\{i:a_i>0\}$。该次数的 $K_k$ 部分由基元
$$
 x^{a-\mathbf1_S}\otimes e_S,
 \qquad S\subseteq P,\quad |S|=k
$$
组成，其中 $e_S$ 按递增顺序外积且 $e_\varnothing=1$。在这些归一化基元下，边界仅是有符号地删去一个元素，因乘 $x_i$ 恰补齐指数。若 $a=0$，只有空集合基元，映到增广目标的次数零部分是同构。若 $a\ne0$，选 $i_0\in P$。把归一化基记为外积 $e_S$，在不含 $i_0$ 的外积左侧插入 $e_{i_0}$ 并按外积反交换关系重排（若已含它则为零），定义 $h(e_S)=e_{i_0}\wedge e_S$。在此记号下删点边界满足
$$
 \partial(e_{i_0}\wedge e_S)=e_S-e_{i_0}\wedge\partial e_S.
$$
若外积已经含 $i_0$，边界中只有删去 $i_0$ 的项在再插入时非零，且重排符号抵消原删点符号，所得仍为 $e_S$。因此全部情况下都有 $\partial h+h\partial=\operatorname{id}$。于是固定非零多次数的复形正合，因为循环必等于其 $h$ 像的边界；该次数的增广目标为零。逐次数正合即整体正合，证明结论。证毕。

这一自由分辨称为变量序列的 Koszul 分辨。由 Tor 的计算方式，将它与 $B_n$ 作 $R$ 上的张量即得到计算 $\operatorname{Tor}^R(B_n,\mathbb k)$ 的复形。（交换环上可用两个输入模任一的自由分辨计算 Tor；这里选计算第二个输入 $\mathbb k$ 的 Koszul 分辨。）其链空间为 $B_n\otimes_\mathbb k\bigwedge^k V$，边界仍为 (91.2) 所诱导。

## 91.3 利用平方零性质计算同调

按 (91.1) 分解
$$
 B_n\otimes\bigwedge^k V
 =\bigwedge^k V\ \oplus\ (U\otimes\bigwedge^k V).
$$
边界在第二个直和分量上恒为零，因为所有 $\overline{x_i}$ 与 $U$ 中元素相乘都为零。在第一个分量上，它变为
$$
 D_k:\bigwedge^k V\longrightarrow U\otimes\bigwedge^{k-1}V,
 \quad e_{i_1}\wedge\cdots\wedge e_{i_k}
 \longmapsto\sum_{a=1}^k(-1)^{a-1}
  \overline{x_{i_a}}\otimes e_{i_1}\wedge\cdots\widehat e_{i_a}\cdots\wedge e_{i_k}.
 \tag{91.3}
$$
对 $k\ge1$，$D_k$ 为单射。理由是每个外积基元 $e_S$ 的像由 $k$ 个不同的张量基元 $(i,S\setminus\{i\})$ 以正负一为系数组成；不同 $S$ 的这些支持不交，因为一个张量基元里的 $i$ 和外积剩余集合的并唯一恢复 $S$。于是不同基元的像线性无关，且每个像非零（任意特征中正负一都非零）。这给出所有 $D_k$ 的秩，不需要除以 $k$，因此不会出现正特征例外。

对于 $k\ge1$，循环空间恰是第二直和部分，而边界空间是 $D_{k+1}$ 的像。因此
$$
 \operatorname{Tor}_k^R(B_n,\mathbb k)
 \cong (U\otimes\bigwedge^k V)/D_{k+1}(\bigwedge^{k+1}V),
 \quad k\ge1.
 \tag{91.4}
$$
第二直和部分中的每个基元总次数为 $k+1$，且 $D_{k+1}$ 保持次数。所以同调全集中于总次数 $k+1$，其维数为
$$
 n\binom nk-\binom n{k+1}
 =k\binom{n+1}{k+1}.
$$
最后恒等式来自 $(k+1)\binom n{k+1}=(n-k)\binom nk$ 与 Pascal 关系。若 $k=n$，约定 $\binom n{n+1}=0$，公式仍成立。$k=0$ 时，边界空间 $D_1(V)=U$，故同调为 $B_n/U\cong\mathbb k$ 集中于次数零。总结如下：
$$
 \boxed{\beta_{0,0}=1,\qquad
 \beta_{k,k+1}=k\binom{n+1}{k+1}\quad(1\le k\le n),}
 \tag{91.5}
$$
其余 Betti 数为零。这不仅得到总秩，还表明圈停车代数除了首个自由模外，其最小分辨的每一阶的总次数偏移只增加一。

引入记录同调次数的变量 $z$，定义总 Betti 多项式
$$
 P_{B_n}(z)=1+\sum_{k=1}^n k\binom{n+1}{k+1}z^k.
$$
例如三角形 $n=2$ 得 $1+3z+2z^2$，四边形 $n=3$ 得 $1+6z+8z^2+3z^3$，五边形 $n=4$ 得 $1+10z+20z^2+15z^3+4z^4$。最高系数 $n$ 正是圈停车代数的底座维数。

## 91.4 不同变量集上的 Betti 多项式相乘

设 $R_1,R_2$ 为不同变量集上的两个多项式环，$M_i$ 为其有限维分次商代数，令 $R=R_1\otimes_\mathbb k R_2$，$M=M_1\otimes_\mathbb k M_2$。分别构造两个变量集的 Koszul 分辨，再与 $M_i$ 张量，得到复形 $C_\bullet,D_\bullet$。整个变量集的外积空间有分解
$$
 \bigwedge^k(V_1\oplus V_2)
 \cong\bigoplus_{a+b=k}\bigwedge^aV_1\otimes\bigwedge^bV_2.
$$
选择先列 $V_1$ 外积因子再列 $V_2$ 的顺序，Koszul 边界中删除后组因子产生额外的 $(-1)^a$ 符号。因此计算 $M$ 的 Tor 的复形就是总张量复形
$$
 (C\otimes D)_k=\bigoplus_{a+b=k}C_a\otimes_\mathbb k D_b,
 \quad d(c\otimes d')=d_Cc\otimes d'+(-1)^a c\otimes d_Dd'
 \quad(c\in C_a).
 \tag{91.6}
$$

我们给出这个情形的向量空间 Künneth 公式的完整证明。对于任意有限长的有限维分次向量空间链复形 $C$，在每阶用 $Z_a=\ker d_C$、$B_a=\operatorname{im}d_C:C_{a+1}\to C_a$，选取 $H_a$ 为 $B_a$ 在 $Z_a$ 中的补空间，$L_a$ 为 $Z_a$ 在 $C_a$ 中的补空间。由于边界保持内部总次数，可以逐次数选择这些补空间，于是
$$
 C_a=B_a\oplus H_a\oplus L_a.
$$
边界限制 $d_C:L_a\to B_{a-1}$ 为双射（核为零，且像等于整个边界空间），并在 $B_a,H_a$ 上为零。故复形分成零边界的代表同调空间 $H$，以及若干由双射 $L_a\to B_{a-1}$ 组成的二项可收缩复形。后一类存在同伦 $h$，在 $B_{a-1}$ 上定义为该双射的逆、在 $L_a$ 上为零，满足 $d_Ch+hd_C=\operatorname{id}$。对任意另一复形 $D$，在其张量上用 $h\otimes\operatorname{id}$，两次作用 (91.6) 后，涉及 $d_D$ 的交叉项符号因 $h$ 提高阶数一而相消，剩余 $(d_Ch+hd_C)\otimes\operatorname{id}$ 为恒等。因此可收缩部分张量后仍可收缩。

这样 $C\otimes D$ 的同调等于 $H(C)\otimes D$ 的同调，而后者只把 $D$ 按 $C$ 的同调基作次数移位和直和。因此
$$
 H_k(C\otimes D)\cong\bigoplus_{a+b=k}H_a(C)\otimes H_b(D)
$$
且保持内部次数加法。记总次数与同调次数的双变量 Betti 多项式
$$
 P_M(z,t)=\sum_{k,j}\beta_{k,j}(M)z^k t^j,
$$
由此得到
$$
 \boxed{P_M(z,t)=P_{M_1}(z,t)P_{M_2}(z,t).}
 \tag{91.7}
$$
特别地置 $t=1$ 得总 Betti 多项式的乘法。对于变量不交的图停车代数，上一章已经证明代数本身张量分解，因此 (91.7) 可以直接用于割点粘合。

## 91.5 由边和圈的逐次粘合得到的图

考虑从一个根顶点开始，每一步将一条新边或一个新简单圈的某个顶点与已有图的某个顶点相认，其余顶点均为新顶点。这样获得一类连通简单图，其中任意两个简单圈最多共享一个顶点；这里直接以该构造为假设，不需要额外证明一般仙人掌图的分块定理。若有 $b$ 条单边块和 $s$ 个圈块，圈长度为 $N_1,\ldots,N_s$，则反复应用 (90.3) 与 (91.7) 就可以计算全图的 Betti 多项式。

单条边的停车代数是 $\mathbb k[x]/(x)$，其自由分辨只有 $R(-1)\xrightarrow{x}R$，因此双变量 Betti 多项式为 $1+zt$。一个长度为 $N_i$ 的圈块有 $N_i-1$ 个非根变量，利用 (91.5)，得
$$
 \boxed{
 P_G(z,t)=(1+zt)^b
    \prod_{i=1}^s\left(1+\sum_{k=1}^{N_i-1}
              k\binom{N_i}{k+1}z^k t^{k+1}\right).
 }
 \tag{91.8}
$$
进行归纳时始终以初始根为全图根，后添加块的根取粘合点，因而每次张量积使用的新变量确实与已有变量不交。最高同调次数为总非根点数
$$
 b+\sum_i(N_i-1),
$$
其 Betti 系数为 $\prod_i(N_i-1)$，与逐块底座维数相乘一致。若没有任何块，图为单根点，乘积为空积一，代数为底域，公式仍成立。

例如两个三角形在同一点粘合并再加一条边，根取初始粘合构造的起点，则总 Betti 多项式为
$$
 (1+z)(1+3z+2z^2)^2
 =1+7z+19z^2+25z^3+16z^4+4z^5.
$$
该图有五个非根变量，最高阶自由分辨有四个生成元；而其 Hilbert 多项式是 $(1+2t)^2$，并未因一条桥而改变。这显示 Betti 数会记录比总维数或 Hilbert 多项式更细的代数嵌入信息。

## 习题

<div data-mb-exercise="ch91-ex01">

求六顶点简单圈停车代数的全部总 Betti 数，并给出每个非零同调阶所处的内部总次数。

</div>

<div data-mb-exercise="ch91-ex02">

对四顶点圈，使用 (91.3) 显式写出 $D_2(e_1\wedge e_3)$，并用张量基支持不交的论证独立核对 $D_2$ 的秩，进而求 $\beta_{1,2}$。

</div>

<div data-mb-exercise="ch91-ex03">

设三角形和四边形在一个公共点粘合，根在三角形中。求其总 Betti 多项式，并计算其最高阶 Betti 数和总 Hilbert 多项式。

</div>

<div data-mb-exercise="ch91-ex04">

一张图是有 $b$ 条边的树，每条边都视为单边块，从根出发逐步添加。求全部 $\beta_{k,j}$，并与变量的 Koszul 分辨相比较。

</div>

<div data-mb-exercise="ch91-ex05">

若一张由边及简单圈逐次粘合的图共有两个圈块和三条单边块，其中圈长度分别为三和四，求最高同调次数、该阶的内部次数、Betti 数以及最低非零正同调阶的不同内部次数及维数。

</div>
