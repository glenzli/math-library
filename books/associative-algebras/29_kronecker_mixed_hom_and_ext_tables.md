# 第二十九章　知道所有块以后，哪些箭还能从一类块走到另一类

Kronecker 分类告诉我们一个表示由哪些不可分解块组成，却没有告诉我们，两份块之间的线性映射是否非零。尤其是，能从一类块走向另一类，并不意味着反方向也能走；原本没有非零同态的方向，还可能有很大的扩张空间。本章先把一条同态写成沿两条平行箭逐列推进的方程，再将同一组方程放到短正合列的交叉位置。这样，同态和扩张的维数就能在一张表里相互核对。

## 29.1　从多项式块发出的同态怎样逐列延续

沿用[第二十七章](27_kronecker_reflections_and_unbalanced_indecomposable_blocks.md)与[第二十八章](28_kronecker_square_regularity_and_polynomial_minimal_indices.md)的 $\mathcal P_r,\mathcal I_r,\mathcal R_{\lambda,h}$。本章取 $k=\mathbb C$。考察从 $\mathcal P_r$ 到任意表示 $N=(U',V';C,D)$ 的同态 $(f,g)$。若 $r\ge1$，源、目标的单项式基分别记为 $u_0,\ldots,u_{r-1}$ 与 $v_0,\ldots,v_r$。写 $x_j=f(u_j)$。由于原来的两条箭分别将 $u_j$ 送到 $v_j$ 与 $v_{j+1}$，需要
$$
 g(v_j)=Cx_j,\quad g(v_{j+1})=Dx_j
 \quad(0\le j<r),\qquad
 Cx_{j+1}=Dx_j \quad(0\le j<r-1).
\tag{29.1}
$$
因此只要 $x_j$ 满足最后一组等式，就确定唯一的 $g$；同一个 $v_j$ 被两边赋值时，也由该等式保证一致。若 $r=0$，第一端为零，第二端只有一个基元，所以同态由 $V'$ 中任意一个像决定。

- 当靶为 $\mathcal P_s$，递推式成为 $x_{j+1}=zx_j$。初始多项式 $x_0$ 的次数至多为 $s-r$，否则最后一个不属于指定源空间。等价地，同态是两端同时乘一个次数至多 $s-r$ 的多项式；负次数界只允许零。$r=0$ 时仍适用这一直观写法，此时第二端的像是次数至多 $s$ 的多项式。
- 当靶为 $\mathcal I_s$，其第一端的坐标为 $0,\ldots,s$，两箭分别取前 $s$ 项和后 $s$ 项。于是 $(x_{j+1})_i=(x_j)_{i+1}$，即所有行共享一条被逐次滑动的坐标串。每份解由首行的 $s+1$ 个坐标以及其余 $r-1$ 行各自末坐标确定，合计 $r+s$ 个；$r=0$ 时恰是第二端的 $s$ 个坐标。
- 当靶为有限参数的 $\mathcal R_{\lambda,h}$，$C=I$，从任意首向量逐次乘 $D$ 即得全串；当靶为 $\mathcal R_{\infty,h}$，$D=I$，则从任意末向量逐次乘 $C$ 逆向填满。两种情形都贡献 $h$ 个自由度，$r=0$ 时也是 $h$ 个。

## 29.2　反方向的零不是缺少例子，而是方程逼出来的

对源 $\mathcal I_r$，若 $r=0$，两箭从一个点同去零；同态的第一端像是靶两箭的公共核，因此只要靶有一条单射，就只能为零。若 $r\ge1$，用 $u_0,\ldots,u_r$ 与 $v_0,\ldots,v_{r-1}$，第一箭把 $u_r$ 杀掉并将其余按序送到第二端，第二箭把 $u_0$ 杀掉并使 $u_j\mapsto v_{j-1}$。若靶的第一条箭 $C$ 是单射，则 $C f(u_r)=0$ 迫使 $f(u_r)=0$，接着 $g(v_{r-1})=D f(u_r)=0$ 以及 $C f(u_{r-1})=0$，如此向前，所有分量都为零。若靶的第二箭 $D$ 是单射，从 $u_0$ 开始向后同样得零。因而 $\mathcal I_r$ 发到 $\mathcal P_s$ 或任一正则块的同态为零。对偶给出正则块发到 $\mathcal P_s$ 的同态也为零；正则块的对偶仍在同一参数同一长度（单 Jordan 块的转置由反序基得到），故正则块发到 $\mathcal I_s$ 的同态维数从上一节读出。两份 $\mathcal I$ 间也用对偶将顺序反过来。

记 $b_{\lambda,h;\mu,\ell}$ 为 $\lambda=\mu$ 时的 $\min(h,\ell)$，否则为零。这正是[第二十六章](26_kronecker_regular_hom_ext_and_nilpotent_extensions.md)算过的两份正则块间的同态及扩张维数。写 $x_+=\max(x,0)$。汇总上面的同态，行是源，列是靶：
$$
\begin{array}{c|ccc}
 \dim\operatorname{Hom}&\mathcal P_s&\mathcal R_{\mu,\ell}&\mathcal I_s\\ \hline
 \mathcal P_r&(s-r+1)_+&\ell&r+s\\
 \mathcal R_{\lambda,h}&0&b_{\lambda,h;\mu,\ell}&h\\
 \mathcal I_r&0&0&(r-s+1)_+
\end{array}
\tag{29.2}
$$

## 29.3　把同一箭方程挪到短正合列的交叉块

设 $M=(U,V;A,B)$，$N=(U',V';C,D)$，维数向量依次为 $(a,b)$、$(a',b')$。对逐顶点短正合的扩张 $0\to N\to E\to M\to0$，两顶点各选分裂，箭矩阵形如
$$
 \begin{pmatrix}C&L_A\\0&A\end{pmatrix},
 \qquad
 \begin{pmatrix}D&L_B\\0&B\end{pmatrix}
 \quad (L_A,L_B:U\to V').
$$
没有额外的路径关系，所以任意交叉块都给扩张。若换两个截面，差记为 $u:U\to U'$、$v:V\to V'$，两个交叉块的改变量是 $(Cu-vA,Du-vB)$；这种换动也给出保持两端的所有扩张等价。由两份扩张直和后沿对角拉回、沿加法推出，交叉块逐项相加，所以这个向量空间的商就是 Yoneda $\operatorname{Ext}^1(M,N)$。于是正合列为
$$
\begin{aligned}
0\longrightarrow\operatorname{Hom}(M,N)&\longrightarrow
 \operatorname{Hom}(U,U')\oplus\operatorname{Hom}(V,V')\\
 &\xrightarrow{(u,v)\mapsto(Cu-vA,\,Du-vB)}
 \operatorname{Hom}(U,V')^{\oplus2}\longrightarrow
 \operatorname{Ext}^1(M,N)\longrightarrow0.
\end{aligned}
\tag{29.3}
$$
左边是因为核条件恰是同态的两个箭交换式。维数交替相加即得
$$
 \dim\operatorname{Hom}(M,N)-\dim\operatorname{Ext}^1(M,N)
 =aa'+bb'-2ab'.
\tag{29.4}
$$
例如 $\mathcal I_r\to\mathcal P_s$ 的右端是 $-r-s-2$，同态虽为零，却有 $r+s+2$ 维扩张。逐项代入得到：
$$
\begin{array}{c|ccc}
 \dim\operatorname{Ext}^1&\mathcal P_s&\mathcal R_{\mu,\ell}&\mathcal I_s\\ \hline
 \mathcal P_r&(r-s-1)_+&0&0\\
 \mathcal R_{\lambda,h}&h&b_{\lambda,h;\mu,\ell}&0\\
 \mathcal I_r&r+s+2&\ell&(s-r-1)_+
\end{array}
\tag{29.5}
$$
两表的行列都没有互换。式 (29.5) 的某个条目只说明有多少非平凡扩张方向，不直接说明每个扩张的中项会分成哪些块。下一章将选出有明确因子分解性质的序列来算。

## 习题

<div data-mb-exercise="ch29-ex01">

写出 $\mathcal P_1\to\mathcal P_3$ 的同态的一组基，再求反向同态与反向 $\operatorname{Ext}^1$ 的维数。

</div>

<div data-mb-exercise="ch29-ex02">

用 (29.1) 将 $\mathcal P_2\to\mathcal I_1$ 的同态写成两行坐标，并验证所有这样的坐标恰有三个独立参数。求这一方向的扩张维数。

</div>

<div data-mb-exercise="ch29-ex03">

不用直接查 (29.5)，以 (29.3) 的两个矩阵空间求 $\operatorname{Ext}^1(\mathcal I_1,\mathcal P_0)$ 的维数。说明变化截面的那项映射为什么是单射。

</div>

<div data-mb-exercise="ch29-ex04">

对 $\mathcal P_2\to\mathcal R_{\infty,2}$，直接写出两个源像向量的关系，求同态维数。再求反向的同态与扩张维数。

</div>

<div data-mb-exercise="ch29-ex05">

描述所有 $0\to\mathcal P_0\to E\to\mathcal I_0\to0$ 的扩张类。说明为什么非零扩张类由非零二维向量表示，而它们的中项按同构分类时只需一个射影参数。

</div>

[本章习题解答](SOLUTIONS.md#第二十九章)
